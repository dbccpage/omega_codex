import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.CardinalityPower
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.FixedPoints
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.Extension
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.Extensionality
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ReductionCompatibility
import Gln.AnabelianGeometry.Foundations.Algebra.DerivativeUnit.Main

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsChi

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsW FibPtsW2 FibPtsW3 FibPtsFib
  TeichmuellerIterate AlgebraMapIterate Classical

section Base
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k)

include hq in
theorem pow_q_pow_eq_self (j : ℕ) (a : k) : a ^ (q ^ j) = a := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hq, TeichmullerLiftPowers.pow_natCard_eq_self]

include hq in
theorem algebraMap_pow_card_pow_eq_self (j : ℕ) (a : k) :
    (algebraMap k (AlgebraicClosure k) a) ^ (q ^ j) = algebraMap k (AlgebraicClosure k) a := by
  rw [← map_pow, pow_q_pow_eq_self q hq]

theorem tQ_eq_of_mem_WF (Q : ℕ) (x : AlgebraicClosure k) (h : om.om x ∈ TeichmullerWittSubring k om Q) :
    tQ om Q x = ⟨om.om x, h⟩ := by
  unfold tQ
  rw [dif_pos h]

theorem teichmullerLift_eq_mk (Q : ℕ) (a : k) (h : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om Q) :
    tk om Q a = ⟨om.om (algebraMap k (AlgebraicClosure k) a), h⟩ := by
  unfold tk
  rw [dif_pos h]

variable (j F2 : ℕ) (hQ2 : q ^ j = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ)

include hq in
theorem incl_teichmullerLift (a : k) (hm : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (q ^ j)) :
    incl om q j (tk om q a) = ⟨om.om (algebraMap k (AlgebraicClosure k) a), hm⟩ := by
  apply Subtype.ext
  unfold incl
  rw [Subring.coe_inclusion, TeichmullerLiftPowers.coe_teichmullerLift om q hq]

include hq in
theorem res_inclusion_teichmullerLift (a : k) :
    truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ (iR om q j κ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k _ a := by
  have hm : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (q ^ j) :=
    teichmuller_mem_of_pow_eq_self om (q ^ j) F2 hQ2 _ (algebraMap_pow_card_pow_eq_self q hq j a)
  have e1 : iR om q j κ (Ideal.Quotient.mk _ (tk om q a)) =
      Ideal.Quotient.mk _ (incl om q j (tk om q a)) := Ideal.quotientMap_mk
  rw [e1, truncatedWittResidueMap_mk, incl_teichmullerLift om q hq j a hm, wittResidueMap_teichmuller]

include hq in
theorem res_teichmullerLift (a : k) :
    truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ (Ideal.Quotient.mk _ (tk om (q ^ j) a)) = algebraMap k _ a := by
  have hm : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (q ^ j) :=
    teichmuller_mem_of_pow_eq_self om (q ^ j) F2 hQ2 _ (algebraMap_pow_card_pow_eq_self q hq j a)
  rw [truncatedWittResidueMap_mk, teichmullerLift_eq_mk om _ a hm, wittResidueMap_teichmuller]

theorem res_teichmullerLift_of_pow_eq_self (x : AlgebraicClosure k) (hx : x ^ (q ^ j) = x) :
    truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ (Ideal.Quotient.mk _ (tQ om (q ^ j) x)) = x := by
  rw [truncatedWittResidueMap_mk, tQ_eq_of_mem_WF om _ x (teichmuller_mem_of_pow_eq_self om (q ^ j) F2 hQ2 x hx), wittResidueMap_teichmuller]

end Base

section Chi
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k))

theorem map_yk_ne_zero {L : Type} [Field L] (χ : LevelAdjoinRootRing om q κ Fs Fb →+* L) : χ (yk om q κ Fs Fb) ≠ 0 := by
  have hE := IsLocalization.Away.algebraMap_isUnit (S := A0k om q κ Fs)
    (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X])
  have hX : IsUnit (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) X) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right X _)) hE
  have := (hX.map (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb))).map χ
  exact this.ne_zero

theorem map_yk_sub_tk_ne_zero {L : Type} [Field L] (χ : LevelAdjoinRootRing om q κ Fs Fb →+* L) (a : k) (ha : a ∈ Fs) :
    χ (yk om q κ Fs Fb) - χ (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) ≠ 0 := by
  have hE := IsLocalization.Away.algebraMap_isUnit (S := A0k om q κ Fs)
    (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X])
  have hmem : (Ideal.Quotient.mk _ (tk om q a) : WittLevelRing om q κ) ∈ TeichmullerLiftedPoints om q κ Fs :=
    Finset.mem_image_of_mem _ ha
  have hX : IsUnit (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)
      (X - C (Ideal.Quotient.mk _ (tk om q a)))) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) X)) hE
  have := (hX.map (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb))).map χ
  rw [map_sub, map_sub, map_sub] at this
  rw [alg_eq]
  exact this.ne_zero

end Chi

section Eta
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) (κ : ℕ) (hκ : 1 ≤ κ)
  (j F2 : ℕ) (hQ2 : q ^ j = p ^ F2) (Fs : Finset k) (Fb : Polynomial (Polynomial k))
  (ev : A0k om (q ^ j) κ Fs →+* WittLevelRing om (q ^ j) κ) (z : WittLevelRing om (q ^ j) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ j) κ Fs) (C r)) = r)

include hz2 in
theorem eta_C (r : WittLevelRing om q κ) :
    (ev.comp (i0 om q j κ Fs)) (algebraMap _ (A0k om q κ Fs) (C r)) = iR om q j κ r := by
  rw [RingHom.comp_apply, i0_alg, Polynomial.map_C, hz2]

include hq hz1 hz2 in
theorem eta_res (χ : LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k)
    (hstd : ∀ a : k, χ (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k _ a)
    (hy : χ (yk om q κ Fs Fb) = truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ z) :
    (truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ).comp (ev.comp (i0 om q j κ Fs)) =
      χ.comp (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)) := by
  have hc := charP_cl (p := p) (k := k)
  have hW : (truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ).comp (iR om q j κ) =
      χ.comp (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb)) :=
    TeichmullerRingExtensionProof.teichmullerRingExtension_holds p k om q κ hq (AlgebraicClosure k) (CharP.cast_eq_zero _ p) _ _
      (fun a => by
        rw [RingHom.comp_apply, RingHom.comp_apply, res_inclusion_teichmullerLift om hadd q hq j F2 hQ2 κ hκ, hstd])
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply]
    rw [← RingHom.comp_apply ev, eta_C om q κ j Fs ev hz2, ← alg_eq]
    exact congrArg (fun f => f r) hW
  · simp only [RingHom.comp_apply]
    have hyk : AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) X) =
        yk om q κ Fs Fb := rfl
    rw [i0_alg, Polynomial.map_X, hyk, hy]
    exact congrArg _ hz1

include hq hz1 hz2 in
theorem pair_std (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q j κ Fs))) →ₐ[WittLevelRing om (q ^ j) κ]
      WittLevelRing om (q ^ j) κ) (a : k) :
    truncatedWittResidueMap₂ om hadd (q ^ j) F2 hQ2 κ hκ (x (fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb)
      (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))))) = algebraMap k _ a := by
  rw [alg_eq, fibreSpecialization_of, eta_C om q κ j Fs ev hz2, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, res_inclusion_teichmullerLift om hadd q hq j F2 hQ2 κ hκ]

include hz1 in
theorem pair_y (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q j κ Fs))) →ₐ[WittLevelRing om (q ^ j) κ]
      WittLevelRing om (q ^ j) κ) :
    x (fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (yk om q κ Fs Fb)) = z := by
  rw [fibreSpecialization_yk om q κ Fs Fb j ev z hz1, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

end Eta

end FibPtsChi
end G
end PadicSections
