import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace BCC125

/-- Later stages preserve every membership decision at and below an earlier sample. -/
theorem cutoff_preserved (stage : ℕ → Set ℕ) (sample : ℕ → ℕ)
    (hstage : Monotone stage) (hsample : Monotone sample)
    (hlocal : ∀ k ℓ, ℓ ≤ sample k → ℓ ∈ stage (k + 1) → ℓ ∈ stage k)
    (j ℓ : ℕ) (hle : ℓ ≤ sample j) :
    ℓ ∈ (⋃ k, stage k) ↔ ℓ ∈ stage j := by
  have from_later : ∀ d : ℕ, ℓ ∈ stage (j + d) → ℓ ∈ stage j := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using (id : ℓ ∈ stage j → ℓ ∈ stage j)
    | succ d ih =>
      intro h
      have hd : j ≤ j + d := by omega
      exact ih (hlocal (j + d) ℓ (hle.trans (hsample hd)) (by
        simpa only [Nat.add_succ] using h))
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    by_cases hkj : k ≤ j
    · exact hstage hkj hk
    · have eq : j + (k - j) = k := by omega
      exact from_later (k - j) (eq.symm ▸ hk)
  · exact Set.mem_iUnion_of_mem j

/-- The entropy loss when the decorated part of a mixed graph is balanced. -/
theorem balanced_loss (n i : ℝ) (hi : 0 ≤ i) (hhalf : 2 * i ≤ n) :
    -(n - i) * i / 3 + i ^ 2 / 4 ≤ -n * i / 24 := by
  have hs := mul_nonneg hi (sub_nonneg.mpr hhalf)
  nlinarith only [hs]

/-- The upper bound for the quadratic contribution of an unbalanced marking. -/
theorem unbalanced_loss (n i : ℝ) (hi : 0 ≤ i) (hhalf : 2 * i ≤ n) :
    2 * (n - i) ^ 2 / 9 + i ^ 2 / 4 ≤ 2 * n ^ 2 / 9 := by
  have hs := mul_nonneg hi (show 0 ≤ 16 * n - 17 * i by linarith only [hi, hhalf])
  nlinarith only [hs]

open Filter Topology

/-- A sequence with the two indicated subsequential limits cannot converge. -/
theorem no_density_limit (density : ℕ → ℝ) (lower upper : ℕ → ℕ)
    (hl : Tendsto lower atTop atTop) (hu : Tendsto upper atTop atTop)
    (hlo : Tendsto (density ∘ lower) atTop (𝓝 (1 / 4)))
    (hhi : Tendsto (density ∘ upper) atTop (𝓝 (3 / 4))) :
    ¬ ∃ limit, Tendsto density atTop (𝓝 limit) := by
  rintro ⟨limit, h⟩
  have h1 : limit = 1 / 4 := tendsto_nhds_unique (h.comp hl) hlo
  have h2 : limit = 3 / 4 := tendsto_nhds_unique (h.comp hu) hhi
  norm_num at h1 h2
  linarith

end BCC125
