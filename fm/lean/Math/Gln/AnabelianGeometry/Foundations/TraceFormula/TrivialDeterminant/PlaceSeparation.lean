import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.UnitIdealStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem regularOff_separates_places : RegularFunctionsSeparatePlaces := by
  classical
  intro k F _ _ _ _ hF S V0 hV0 P P' hP hP' hne
  obtain ⟨⟨g, hg⟩, hU, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hPV : P ≠ V0 := fun h => hV0 (h ▸ hP)
  have hP'V : P' ≠ V0 := fun h => hV0 (h ▸ hP')
  set X : HDiv k F := Finsupp.single V0 ((2 * g + 2 : ℕ) : ℤ) - Finsupp.single P' 1 with hX
  set X2 : HDiv k F := X - Finsupp.single P 1 with hX2
  have hdX : HDiv.deg X = 2 * (g : ℤ) + 1 := by
    rw [hX, RiemannRochInterpolation.deg_sub, RiemannRochInterpolation.deg_single, RiemannRochInterpolation.deg_single, hdeg, hdeg]
    push_cast; ring
  have hdX2 : HDiv.deg X2 = 2 * (g : ℤ) := by
    rw [hX2, RiemannRochInterpolation.deg_sub, RiemannRochInterpolation.deg_single, hdeg, hdX]
    push_cast; ring
  have hr1 := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := X) (by rw [hdX]; linarith)
  have hr2 := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := X2) (by rw [hdX2]; linarith)
  have hle : X2 ≤ X := by
    intro V
    simp only [hX2, Finsupp.coe_sub, Pi.sub_apply]
    have : (0 : ℤ) ≤ Finsupp.single P 1 V := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    omega
  have hsub : LSp X2 ≤ LSp X := fun f hf =>
    (K.mem_riemannRochSpace_iff_inL₇ X f).2 (RiemannRochInterpolation.inL_mono hle ((K.mem_riemannRochSpace_iff_inL₇ X2 f).1 hf))
  obtain ⟨y, hyX, hyX2⟩ : ∃ y, y ∈ LSp X ∧ y ∉ LSp X2 := by
    by_contra h
    push Not at h
    have heq : LSp X2 = LSp X := le_antisymm hsub fun f hf => h f hf
    rw [heq, hr1, hdX] at hr2
    rw [hdX2] at hr2
    linarith
  have hyL : InL X y := (K.mem_riemannRochSpace_iff_inL₇ X y).1 hyX
  have hXV : ∀ V : HPlace k F, V ≠ V0 → X V = -(if V = P' then 1 else 0) := by
    intro V hV
    simp only [hX, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    rw [if_neg (Ne.symm hV)]
    by_cases h : V = P'
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]; simp
  refine ⟨y, ?_, ?_, ?_⟩
  · intro V hV
    have hVV : V ≠ V0 := fun h => hV0 (h ▸ hV)
    obtain ⟨t, ht⟩ := hU V
    have h1 := hyL V t ht
    have h2 : V.1.valuation t ^ (-(X V)) ≤ V.1.valuation t ^ (0 : ℤ) :=
      (ResidueValueDivisor.zpow_unif_le_iff ht _ _).2 (by rw [hXV V hVV]; split_ifs <;> omega)
    rw [zpow_zero] at h2
    exact (V.1.valuation_le_one_iff y).1 (h1.trans h2)
  · obtain ⟨t, ht⟩ := hU P'
    have h1 := hyL P' t ht
    rw [hXV P' hP'V, if_pos rfl, neg_neg, zpow_one] at h1
    exact lt_of_le_of_lt h1 ht.1
  · intro hlt
    apply hyX2
    refine (K.mem_riemannRochSpace_iff_inL₇ X2 y).2 fun V t ht => ?_
    by_cases hVP : V = P
    · subst hVP
      have e : X2 V = -1 := by
        simp only [hX2, Finsupp.coe_sub, Pi.sub_apply, hXV V hPV, Finsupp.single_apply]
        simp [hne]
      rw [e, neg_neg, zpow_one]
      exact ht.2 y hlt
    · have e : X2 V = X V := by
        simp only [hX2, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hVP)]
        ring
      rw [e]
      exact hyL V t ht

end G
end PadicSections
