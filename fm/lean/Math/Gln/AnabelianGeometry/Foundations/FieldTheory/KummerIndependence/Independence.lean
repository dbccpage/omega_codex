import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.TorsionCount
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.ThreeLinearFunctions
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.AlgebraicConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.StableSubfield

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE Polynomial

variable {F : Type} [Field F]

def GeometricAutRestrict (p : ℕ) (c : F) (σ : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F)) :
    MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c where
  toFun x := ⟨σ x, kummerIndependence_stab p c σ x.2⟩
  invFun x := ⟨σ.symm x, kummerIndependence_stab p c σ.symm x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply _)
  right_inv x := Subtype.ext (σ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul σ _ _)
  map_add' x y := Subtype.ext (map_add σ _ _)
  commutes' r := Subtype.ext ((σ.restrictScalars (RatFunc F)).commutes r)

theorem kummerRootsIndependent_holds : KummerRootsIndependent := by
  intro p _ F _ _ _ c hc0 hc1 N hN hcop y hy e hs
  have hp : p.Prime := Fact.out
  have hndvd : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 hcop.symm
  have hNF : (N : F) ≠ 0 := fun h => hndvd ((CharP.cast_eq_zero_iff F p N).1 h)
  have hNC : (N : Cl (RatFunc F)) ≠ 0 := by
    rw [← map_natCast (algebraMap F (Cl (RatFunc F)))]
    exact (_root_.map_ne_zero _).2 hNF
  have hy0 : ∀ w, (y w : Cl (RatFunc F)) ≠ 0 := fun w h0 => by
    have := hy w
    rw [h0, zero_pow (by omega), branchRationalFunctions_eq] at this
    exact branchRationalFunctions_ne c w ((map_eq_zero _).1 this.symm)
  let Y : Cl (RatFunc F) := ∏ w, (y w : Cl (RatFunc F)) ^ e w
  have hY0 : Y ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (hy0 w)
  have hYf : Y ^ N = ∏ w, fF c w ^ e w := by
    simp only [Y]
    rw [← Finset.prod_pow]
    simp_rw [← pow_mul, mul_comm _ N, pow_mul, hy]
  have hYN : Y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) (∏ w, BranchRationalFunctions c w ^ e w) := by
    rw [hYf, map_prod]
    simp_rw [map_pow, branchRationalFunctions_eq]
  have hYkz : Y ∈ kz (F := F) p := by
    by_contra hYn
    have hmemN : Y ^ N ∈ kz (F := F) p := by
      rw [hYN]
      exact IntermediateField.algebraMap_mem _ _
    have ha0 : (⟨Y ^ N, hmemN⟩ : kz (F := F) p) ≠ 0 := fun h =>
      hY0 ((pow_eq_zero_iff (by omega)).1 (congrArg Subtype.val h))
    obtain ⟨σ, hσ⟩ := kummerIndependence_move p N hNC Y ⟨Y ^ N, hmemN⟩ ha0 rfl hYn
    have hfix : ∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p →
        GeometricAutRestrict p c σ x = x := by
      intro x hx
      apply Subtype.ext
      exact σ.commutes ⟨x, IntermediateField.subset_adjoin _ _ hx⟩
    have h1 := hs (GeometricAutRestrict p c σ) hfix
    apply hσ
    have : ∏ w, ((GeometricAutRestrict p c σ (y w) : Cl (RatFunc F)) / y w) ^ e w = σ Y / Y := by
      simp only [Y, map_prod, map_pow, Finset.prod_div_distrib, div_pow]
      rfl
    rw [this, div_eq_one_iff_eq hY0] at h1
    exact h1
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 (mem_adjoin_constants_of_mem_kz p hYkz)
  let c' : AlgebraicConstantsRatFuncClosure F := algebraMap F (AlgebraicConstantsRatFuncClosure F) c
  have hc'0 : c' ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hc'1 : c' ≠ 1 := fun h =>
    hc1 ((algebraMap F (AlgebraicConstantsRatFuncClosure F)).injective (h.trans (map_one _).symm))
  have hYN' : Y ^ N = ratFuncVariableInClosure ^ e 0 * (ratFuncVariableInClosure - 1) ^ e 1 *
      (ratFuncVariableInClosure - algebraMap (AlgebraicConstantsRatFuncClosure F) (Cl (RatFunc F)) c') ^ e 2 := by
    rw [hYf, Fin.prod_univ_three]
    rfl
  exact dvd_exponents_of_transcendental ratFuncVariableInClosure transcendental_zz_algebraicConstants c' hc'0 hc'1 N hN e Y hY0 P Q hPQ hYN'

end SUnitExceptionalSet
end G
end PadicSections
