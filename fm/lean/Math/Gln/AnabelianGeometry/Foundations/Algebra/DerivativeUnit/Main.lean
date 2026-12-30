import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Monic
import Gln.AnabelianGeometry.Foundations.Algebra.DerivativeUnit.UnitCriterion
import Gln.AnabelianGeometry.Foundations.Algebra.DerivativeUnit.ReductionMap
import Gln.AnabelianGeometry.Foundations.Algebra.DerivativeUnit.LinearIndependence

noncomputable section

namespace PadicSections
namespace G
namespace DerivativeUnit

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel TeichmullerLiftProperties Classical

theorem derivativeUnit_holds : TeichmullerLiftProperties.DerUnit := by
  intro p _ k K _ _ _ _ _ _hK y Fs th Fb hMD om q _hq π hπ hπk κ
  obtain ⟨hy, _h0Fs, htop, hMon, hdeg, hev, u, hu, hu1⟩ := hMD
  cases κ with
  | zero =>
    have h1 : (1 : WittLevelRing om q 0) = 0 := by
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, pow_zero]
      exact Ideal.mem_span_singleton_self _
    have h2 : (1 : LevelAdjoinRootRing om q 0 Fs Fb) = 0 := by
      rw [← map_one (algebraMap (WittLevelRing om q 0) (LevelAdjoinRootRing om q 0 Fs Fb)), h1, map_zero]
    have := subsingleton_of_zero_eq_one h2.symm
    exact isUnit_of_subsingleton _
  | succ κ' =>
  have hpk : ∀ a ∈ Ideal.span {((p : ConstructionWittRing om q)) ^ (κ' + 1)}, π a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero _), mul_zero]
  set πk : WittLevelRing om q (κ' + 1) →+* k := Ideal.Quotient.lift _ π hpk with hπkdef
  have hπmk : ∀ w, πk (Ideal.Quotient.mk _ w) = π w := fun w => Ideal.Quotient.lift_mk _ _ _
  have hkerπ : ∀ c, πk c = 0 → ∃ w, c = ((p : WittLevelRing om q (κ' + 1))) * w := by
    intro c hc
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [hπmk] at hc
    obtain ⟨v, rfl⟩ := hπk w hc
    exact ⟨Ideal.Quotient.mk _ v, by rw [map_mul, map_natCast]⟩
  set L := IntermediateField.adjoin k {y} with hL
  set yL : L := ⟨y, IntermediateField.mem_adjoin_simple_self k y⟩ with hyLdef
  have hyL : Transcendental k yL := by
    rw [transcendental_iff]
    intro P hP
    apply (transcendental_iff.mp hy) P
    rw [show y = algebraMap L K yL from rfl, Polynomial.aeval_algebraMap_apply, hP, map_zero]
  have hE : (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ' + 1) Fs, (X - C a) : (WittLevelRing om q (κ' + 1))[X]).Monic :=
    monic_X.mul (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a)
  set ρ0 := DerUnitB.awayReduceAevalHom πk yL hyL _ hE with hρ0
  have htk0 : tk om q 0 = 0 := by
    unfold tk
    split_ifs
    · apply Subtype.ext
      show om.om (algebraMap k (AlgebraicClosure k) 0) = 0
      rw [map_zero, om.zero]
    · rfl
  have hlift : ∀ c : k[X], (coefficientwiseWittLift om q (κ' + 1) c).map πk = c := by
    intro c
    ext m
    rw [coeff_map]
    unfold coefficientwiseWittLift
    rw [TeichmullerLiftMonic.sum_mono_coeff c (fun d => Ideal.Quotient.mk _ (tk om q d)) (by simp [htk0]),
      hπmk, hπ]
  have hl0 : coefficientwiseWittLift om q (κ' + 1) 0 = 0 := by simp [coefficientwiseWittLift]
  have hFk : (LevelPolynomialLift om q (κ' + 1) Fs Fb).map ((algebraMap L K).comp ρ0) =
      Fb.map (Polynomial.aeval y).toRingHom := by
    ext m
    rw [coeff_map, coeff_map]
    unfold LevelPolynomialLift
    rw [TeichmullerLiftMonic.sum_mono_coeff Fb _ (by simp [hl0]), RingHom.comp_apply, hρ0,
      DerUnitB.awayReduceAevalHom_algebraMap, DerUnitB.reduceAevalHom_apply, hlift]
    show algebraMap L K (aeval yL (Fb.coeff m)) = aeval y (Fb.coeff m)
    rw [← Polynomial.aeval_algebraMap_apply]
    rfl
  have h0 : (LevelPolynomialLift om q (κ' + 1) Fs Fb).eval₂ ((algebraMap L K).comp ρ0) th = 0 := by
    rw [← eval_map, hFk]; exact hev
  have hFkM := TeichmullerLiftMonic.teichmullerLift_monic p k om q Fs Fb (κ' + 1) hMon
  have hnd : (LevelPolynomialLift om q (κ' + 1) Fs Fb).natDegree = Fb.natDegree := by
    rw [← hFkM.natDegree_map ((algebraMap L K).comp ρ0), hFk, hMon.natDegree_map]
  have hind := DerUnitF.hind y th Fb hMon hdeg hev htop
  rw [← hnd] at hind
  have hu1' : u * (derivative (LevelPolynomialLift om q (κ' + 1) Fs Fb)).eval₂ ((algebraMap L K).comp ρ0) th = 1 := by
    rw [← eval_map, ← derivative_map, hFk, derivative_map]; exact hu1
  have hp : IsNilpotent ((p : A0k om q (κ' + 1) Fs)) := by
    refine ⟨κ' + 1, ?_⟩
    have hR : ((p : WittLevelRing om q (κ' + 1))) ^ (κ' + 1) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [← map_natCast (algebraMap (WittLevelRing om q (κ' + 1)) (A0k om q (κ' + 1) Fs)), ← map_pow, hR, map_zero]
  have hker : ∀ z, ρ0 z = 0 → ∃ w, z = (p : A0k om q (κ' + 1) Fs) * w := by
    intro z hz
    obtain ⟨w, hw⟩ := DerUnitB.exists_eq_mul_of_awayReduceAevalHom_eq_zero πk yL hyL _ hE _ hkerπ z hz
    refine ⟨w, ?_⟩
    rw [hw, map_natCast C, map_natCast]
  have hρc : ∀ g : (WittLevelRing om q (κ' + 1))[X],
      AdjoinRoot.lift ((algebraMap L K).comp ρ0) th h0
        (AdjoinRoot.of _ (algebraMap _ (A0k om q (κ' + 1) Fs) g)) =
        algebraMap L K (aeval yL (g.map πk)) := by
    intro g
    rw [AdjoinRoot.lift_of, RingHom.comp_apply, hρ0, DerUnitB.awayReduceAevalHom_algebraMap, DerUnitB.reduceAevalHom_apply]
  have hinj : ∀ a ∈ Fs, ∀ b ∈ Fs, (Ideal.Quotient.mk (Ideal.span {((p : ConstructionWittRing om q)) ^ (κ' + 1)}) (tk om q a)) =
      Ideal.Quotient.mk _ (tk om q b) → a = b := by
    intro a _ b _ hab
    have := congrArg πk hab
    rwa [hπmk, hπmk, hπ, hπ] at this
  have hEy : algebraMap L K (aeval yL ((X * ∏ a ∈ TeichmullerLiftedPoints om q (κ' + 1) Fs, (X - C a)).map πk)) = LinearFactorProduct₃ y Fs := by
    unfold LinearFactorProduct₃ TeichmullerLiftedPoints
    rw [Polynomial.map_mul, Polynomial.map_prod, Finset.prod_image hinj, map_X, map_mul, aeval_X,
      map_prod, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Polynomial.map_sub, map_X, map_C, hπmk, hπ, map_sub, aeval_X, aeval_C, map_sub,
      ← IsScalarTower.algebraMap_apply]
    rfl
  have hsub : (Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th}).toSubring ≤
      (AdjoinRoot.lift ((algebraMap L K).comp ρ0) th h0).range := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro x (⟨a, rfl⟩ | hx)
    · refine RingHom.mem_range.mpr ⟨AdjoinRoot.of _ (algebraMap (WittLevelRing om q (κ' + 1))[X] (A0k om q (κ' + 1) Fs)
        (C (Ideal.Quotient.mk (Ideal.span {((p : ConstructionWittRing om q)) ^ (κ' + 1)}) (tk om q a)))), ?_⟩
      rw [hρc, map_C, aeval_C, hπmk, hπ, ← IsScalarTower.algebraMap_apply]
    rcases hx with rfl | rfl | rfl
    · refine RingHom.mem_range.mpr ⟨AdjoinRoot.of _ (algebraMap (WittLevelRing om q (κ' + 1))[X] (A0k om q (κ' + 1) Fs) X), ?_⟩
      rw [hρc, map_X, aeval_X]
      rfl
    · refine RingHom.mem_range.mpr ⟨AdjoinRoot.of _ (IsLocalization.Away.invSelf
        (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ' + 1) Fs, (X - C a) : (WittLevelRing om q (κ' + 1))[X])), ?_⟩
      apply eq_inv_of_mul_eq_one_left
      have hm := congrArg (fun z => AdjoinRoot.lift ((algebraMap L K).comp ρ0) th h0
        (AdjoinRoot.of (LevelPolynomialLift om q (κ' + 1) Fs Fb) z))
        (IsLocalization.Away.mul_invSelf (S := A0k om q (κ' + 1) Fs)
          (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ' + 1) Fs, (X - C a) : (WittLevelRing om q (κ' + 1))[X]))
      simp only [map_one] at hm
      rw [map_mul (AdjoinRoot.of _), map_mul (AdjoinRoot.lift _ _ _), hρc, hEy] at hm
      rw [mul_comm]; exact hm
    · exact RingHom.mem_range.mpr ⟨AdjoinRoot.root _, AdjoinRoot.lift_root h0⟩
  exact DerUnitA.unit_of _ hp ρ0 hker _ hFkM th h0 hind u (hsub hu) hu1'

end DerivativeUnit
end G
end PadicSections
