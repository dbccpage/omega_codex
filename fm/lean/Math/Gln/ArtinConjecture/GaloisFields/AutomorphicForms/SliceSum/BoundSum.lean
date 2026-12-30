import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.AbsoluteSum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SliceSumConvergence

theorem sum_slices {T : Type} (S : Set T) (Q : T → ℝ) (hQ : ∀ t, 0 < Q t) (f : T → ℝ≥0∞) (K C P O M : ℝ)
    (hK : 0 ≤ K) (hO : 0 ≤ O) (hM : P + O < M) (hf0 : ∀ t, t ∉ S → f t = 0)
    (hf : ∀ t ∈ S, f t ≤ ENNReal.ofReal (K * (max 1 (Q t)) ^ P * Q t ^ (-M)))
    (hcnt : ∀ x ≥ (1 : ℝ), {t | t ∈ S ∧ Q t ≤ x}.Finite ∧ (({t | t ∈ S ∧ Q t ≤ x}.ncard : ℝ) ≤ C * x ^ O)) :
    ∑' t, f t ≠ ⊤ := by
  have hle : ∀ t, f t ≤ (if t ∈ S ∧ Q t ≤ 1 then f t else 0) +
      (if t ∈ S ∧ 1 < Q t then ENNReal.ofReal (K * Q t ^ (P - M)) else 0) := by
    intro t
    by_cases hS : t ∈ S
    · by_cases hq : Q t ≤ 1
      · rw [if_pos ⟨hS, hq⟩]; exact le_self_add
      · push_neg at hq
        rw [if_neg (fun h => absurd h.2 (not_le.2 hq)), if_pos ⟨hS, hq⟩, zero_add]
        refine (hf t hS).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        rw [max_eq_right hq.le, mul_assoc, ← Real.rpow_add (hQ t), sub_eq_add_neg]
    · rw [hf0 t hS]; exact bot_le
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.2 ⟨?_, dyadic_sum S Q K C P O M hK hO hM hcnt⟩
  obtain ⟨hfin, -⟩ := hcnt 1 le_rfl
  rw [tsum_eq_sum (s := hfin.toFinset) (fun t ht => by
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at ht; rw [if_neg ht])]
  refine ENNReal.sum_ne_top.2 fun t ht => ?_
  split_ifs with h
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf t h.1)
  · exact ENNReal.zero_ne_top
end ArtinGaloisProofs.SliceSumConvergence
