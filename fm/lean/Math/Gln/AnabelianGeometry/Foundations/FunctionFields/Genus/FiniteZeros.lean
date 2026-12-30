import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces

noncomputable section

namespace PadicSections
namespace H

open B V

def PlacesDiscretePosDegree (E FE : Type) [Field E] [Field FE] [Algebra E FE] : Prop :=
  ∀ V : HPlace E FE, (∃ t : FE, IsUnif V t ∧
      ∀ h : FE, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n) ∧ 1 ≤ V.deg

def HasZeroDegreeBound (E FE : Type) [Field E] [Field FE] [Algebra E FE] : Prop :=
  ∀ z : FE, Transcendental E z → ∀ D : HDiv E FE, 0 ≤ D →
      (∀ (V : HPlace E FE) (t : FE), IsUnif V t → 0 < D V → V.1.valuation z ≤ V.1.valuation t ^ D V) →
      D.deg ≤ (Module.finrank (IntermediateField.adjoin E ({z} : Set FE)) FE : ℤ)

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem card_le_deg_sum_single (hP : PlacesDiscretePosDegree E FE) (s : Finset (HPlace E FE)) :
    (s.card : ℤ) ≤ HDiv.deg (∑ V ∈ s, Finsupp.single V (1 : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, CPMove_deg_add, CPMove_deg_single, Finset.card_insert_of_notMem ha]
    have := (hP a).2
    push_cast
    have h1 : (1 : ℤ) ≤ (a.deg : ℤ) := by exact_mod_cast this
    linarith

open Classical in
theorem sum_single_one_apply (s : Finset (HPlace E FE)) (V : HPlace E FE) :
    (∑ W ∈ s, Finsupp.single W (1 : ℤ)) V = if V ∈ s then 1 else 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem finite_zeros_of_transcendental₂ (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE) {z : FE}
    (hz : Transcendental E z) : {V : HPlace E FE | V.1.valuation z < 1}.Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank (IntermediateField.adjoin E ({z} : Set FE)) FE + 1)
  have h0 : (0 : HDiv E FE) ≤ ∑ W ∈ s, Finsupp.single W (1 : ℤ) := by
    intro V
    rw [sum_single_one_apply]
    split_ifs <;> simp
  have h := hZ z hz _ h0 (by
    intro V t ht hV
    rw [sum_single_one_apply] at hV ⊢
    split_ifs with hVs
    · rw [zpow_one]
      exact ht.2 z (hs hVs)
    · rw [if_neg hVs] at hV
      exact absurd hV (lt_irrefl 0))
  have h2 := card_le_deg_sum_single hP s
  rw [hcard] at h2
  push_cast at h2
  linarith

end H
end PadicSections
