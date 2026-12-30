import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PlacesBijective

noncomputable section

open Classical

namespace PadicSections.G.TwistPlaceBijection

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UnderlyingPlaceValue PadicSections.G.TwistPowerIsomorphism PadicSections.G.PlaceComapUniformizer PadicSections.G.ValuationComapComparison₂
  PadicSections.G.PlaceBijectionUnderPowers

theorem bij_holds : PropertyStatements.Bij := by
  intro p k Ω _ _ _ hp hUm C C₁ hC hC₁ i j hT
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hUm.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have : und j = frobeniusTwistPlaceBelow hΩ hT := funext (placeBelow_eq_plc hΩ hT hC hC₁)
  rw [this]
  exact plc_bijective hΩ hT

theorem frobeniusTwistPlacesPullback_holds : PropertyStatements.PuT := by
  intro p k Ω _ _ _ hp hUm C C₁ hC hC₁ i j hT W
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hUm.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have hu_eq : und j = frobeniusTwistPlaceBelow hΩ hT := funext (placeBelow_eq_plc hΩ hT hC hC₁)
  intro W' V t u hW'V ht hu
  have hV : V = und j W' := Subtype.ext (by
    rw [placeBelow_val_eq_comap PadicSections.G.UnderlyingPlaceExists.placeBelow_statement_holds hC hC₁]; exact hW'V.symm)
  subst hV
  by_cases hw : W' = W
  · subst hw
    have hy : IsUnif W' ((Φ hT).symm t) :=
      unif_iso (Φ hT).symm (und j W') W' (by rw [placeBelow_eq_plc hΩ hT hC hC₁ W']; rfl) ht
    have hjt : j t = ((Φ hT).symm t) ^ p ^ i := by rw [← Φ_spec hT, RingEquiv.apply_symm_apply]
    have e1 : (C.pnt (und j W')) (und j W') = 1 := Finsupp.single_eq_same
    have e2 : (p ^ i • C₁.pnt W') W' = ((p ^ i : ℕ) : ℤ) := by
      simp [Cv.pnt]
    rw [e1, e2, zpow_one, zpow_natCast, hjt, map_pow, unif_val_eq W' hy hu]
  · have hne : und j W' ≠ und j W := fun h => hw (by rw [hu_eq] at h; exact (plc_bijective hΩ hT).1 h)
    have e1 : (C.pnt (und j W)) (und j W') = 0 := by
      simp [Cv.pnt, Finsupp.single_apply, Ne.symm hne]
    have e2 : (p ^ i • C₁.pnt W) W' = 0 := by
      simp [Cv.pnt, Finsupp.single_apply, Ne.symm hw]
    rw [e1, e2, zpow_zero, zpow_zero]

end PadicSections.G.TwistPlaceBijection
