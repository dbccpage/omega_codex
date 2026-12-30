import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ResidueMap
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModel.PrimitiveElement

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittReductionRange

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel IntermediateField TruncatedWittResidueMap

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [CharP k p] [Field K] [Algebra k K]
  (om : TeichmullerMapData k p) (q : ℕ) (π : TeichmullerWittSubring k om q →+* k) (κ : ℕ) (y : K) (Fs : Finset k)
  (hT : Transcendental k y) (hπ1 : ∀ a, π (tk om q a) = a)

include hπ1 in
theorem algebraMap_rX_X_mul_prod_eq_Ey : algebraMap k⟮y⟯ K (rX om q π κ y (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a))) =
    LinearFactorProduct₃ y Fs := by
  classical
  rw [algebraMap_rX_eq_eval, eval₂_mul, eval₂_X, eval₂_finsetProd]
  unfold LinearFactorProduct₃ TeichmullerLiftedPoints
  congr 1
  rw [Finset.prod_image (fun a _ b _ hab => by
    have := congrArg (piK om q π κ) hab
    rwa [wittResidueMap_mk, wittResidueMap_mk, hπ1, hπ1] at this)]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply, wittResidueMap_mk, hπ1]

include hπ1 in
theorem exists_algebraMap_baseReduction_eq (x : A0k om q (κ + 1) Fs) :
    ∃ (P : (WittLevelRing om q (κ + 1))[X]) (n : ℕ), algebraMap k⟮y⟯ K (rd0 om q π κ y Fs hT x) =
      P.eval₂ ((algebraMap k K).comp (piK om q π κ)) y * (LinearFactorProduct₃ y Fs)⁻¹ ^ n := by
  obtain ⟨⟨P, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1))[X])) x
  obtain ⟨n, hn⟩ := s.prop
  simp only at hn
  refine ⟨P, n, ?_⟩
  have hs := IsLocalization.mk'_spec (A0k om q (κ + 1) Fs) P s
  have h1 := congrArg (fun z => algebraMap k⟮y⟯ K (rd0 om q π κ y Fs hT z)) hs
  simp only [map_mul, baseReduction_algebraMap] at h1
  rw [← hn, map_pow, map_pow, algebraMap_rX_X_mul_prod_eq_Ey om q π κ y Fs hπ1, algebraMap_rX_eq_eval] at h1
  have hE : LinearFactorProduct₃ y Fs ^ n ≠ 0 := pow_ne_zero _ (PrimitiveElementIntegralModel.Ey_ne_zero_of_transcendental Fs hT)
  show algebraMap _ K (rd0 om q π κ y Fs hT (IsLocalization.mk' _ P s)) = _
  rw [inv_pow, eq_mul_inv_iff_mul_eq₀ hE]
  exact h1

variable (th : K) (Fb : Polynomial (Polynomial k)) (hF : (Fb.map (aeval y).toRingHom).eval th = 0)

theorem rd_Eik_eq_inv_Ey : rd om q π κ y Fs th Fb hT hπ1 hF (Eik om q (κ + 1) Fs Fb) = (LinearFactorProduct₃ y Fs)⁻¹ := by
  unfold rd Eik
  rw [AdjoinRoot.lift_of, RingHom.comp_apply]
  have h : rd0 om q π κ y Fs hT (IsLocalization.Away.invSelf
      (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1))[X])) *
      rX om q π κ y (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a)) = 1 := by
    have e := IsLocalization.Away.mul_invSelf (S := A0k om q (κ + 1) Fs)
      (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1))[X])
    rw [mul_comm] at e
    rw [← baseReduction_algebraMap om q π κ y Fs hT, ← map_mul, e, map_one]
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, algebraMap_rX_X_mul_prod_eq_Ey om q π κ y Fs hπ1]

theorem range_rd_eq_adjoin : Set.range (rd om q π κ y Fs th Fb hT hπ1 hF) =
    (Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    have hy : y ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} := Algebra.subset_adjoin (by simp)
    have hEi : (LinearFactorProduct₃ y Fs)⁻¹ ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} :=
      Algebra.subset_adjoin (by simp)
    have hth : th ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} := Algebra.subset_adjoin (by simp)
    unfold rd
    rw [AdjoinRoot.lift_mk, eval₂_eq_sum, Polynomial.sum_def]
    refine Subalgebra.sum_mem _ (fun n _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hth _))
    rw [RingHom.comp_apply]
    obtain ⟨P, m, hP⟩ := exists_algebraMap_baseReduction_eq om q π κ y Fs hT hπ1 (g.coeff n)
    rw [hP]
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hEi _)
    rw [eval₂_eq_sum, Polynomial.sum_def]
    exact Subalgebra.sum_mem _ (fun j _ => Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hy _))
  · intro z hz
    let R' : Subalgebra k K :=
      { toSubsemiring := (rd om q π κ y Fs th Fb hT hπ1 hF).rangeS,
        algebraMap_mem' := fun c => ⟨_, rd_algebraMap_tk_eq om q π κ y Fs th Fb hT hπ1 hF c⟩ }
    have hle : Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} ≤ R' := by
      rw [Algebra.adjoin_le_iff]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨_, rd_yk_eq om q π κ _ Fs th Fb hT hπ1 hF⟩
      · exact ⟨_, rd_Eik_eq_inv_Ey om q π κ y Fs hT hπ1 th Fb hF⟩
      · exact ⟨_, rd_thk_eq om q π κ y Fs _ Fb hT hπ1 hF⟩
    obtain ⟨a, ha⟩ := hle hz
    exact ⟨a, ha⟩

end TruncatedWittReductionRange
end G
end PadicSections
