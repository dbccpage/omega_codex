import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ResidueMap
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModel.PrimitiveElement

noncomputable section

namespace PadicSections
namespace G
namespace WittLiftReductionKernel

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel IntermediateField TruncatedWittResidueMap

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [CharP k p] [Field K] [Algebra k K]
  (om : TeichmullerMapData k p) (q : ℕ) (π : TeichmullerWittSubring k om q →+* k) (κ : ℕ) (y : K) (Fs : Finset k)
  (hT : Transcendental k y) (hπ2 : ∀ w, π w = 0 → ∃ v, w = (p : TeichmullerWittSubring k om q) * v)

include hT hπ2 in
theorem C_prime_dvd_of_rX_eq_zero (P : (WittLevelRing om q (κ + 1))[X]) (h : rX om q π κ y P = 0) :
    C (p : WittLevelRing om q (κ + 1)) ∣ P := by
  have h2 := congrArg (algebraMap k⟮y⟯ K) h
  rw [algebraMap_rX_eq_eval, map_zero, ← eval₂_map, ← aeval_def] at h2
  have h3 : P.map (piK om q π κ) = 0 := by
    by_contra hne
    exact hT ⟨_, hne, h2⟩
  refine (C_dvd_iff_dvd_coeff _ _).mpr (fun n => ?_)
  have h4 : piK om q π κ (P.coeff n) = 0 := by rw [← coeff_map, h3, coeff_zero]
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (P.coeff n)
  rw [← hw, wittResidueMap_mk] at h4
  obtain ⟨v, rfl⟩ := hπ2 w h4
  exact ⟨Ideal.Quotient.mk _ v, by rw [← hw, map_mul, map_natCast]⟩

include hπ2 in
theorem p_dvd_of_baseReduction_eq_zero (x : A0k om q (κ + 1) Fs) (h : rd0 om q π κ y Fs hT x = 0) :
    (p : A0k om q (κ + 1) Fs) ∣ x := by
  obtain ⟨⟨P, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1))[X])) x
  have hs := IsLocalization.mk'_spec (A0k om q (κ + 1) Fs) P s
  have hP : rX om q π κ y P = 0 := by
    rw [← baseReduction_algebraMap om q π κ y Fs hT, ← hs, map_mul]
    simp only at h
    rw [h, zero_mul]
  obtain ⟨P', rfl⟩ := C_prime_dvd_of_rX_eq_zero om q π κ y hT hπ2 P hP
  refine ⟨IsLocalization.mk' _ P' s, ?_⟩
  show IsLocalization.mk' _ (C (p : WittLevelRing om q (κ + 1)) * P') s = _
  rw [← IsLocalization.mul_mk'_eq_mk'_of_mul, map_natCast C, map_natCast]

variable (th : K) (Fb : Polynomial (Polynomial k))

omit [CharP k p] in
theorem natDegree_Fk_le_natDegree (κ' : ℕ) : (LevelPolynomialLift om q κ' Fs Fb).natDegree ≤ Fb.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have hc := TeichmullerLiftMonic.sum_mono_coeff Fb
    (fun c => algebraMap (WittLevelRing om q κ')[X] (A0k om q κ' Fs) (coefficientwiseWittLift om q κ' c)) (by simp [coefficientwiseWittLift]) N
  rw [show (LevelPolynomialLift om q κ' Fs Fb).coeff N = _ from hc, coeff_eq_zero_of_natDegree_lt hN]
  simp [coefficientwiseWittLift]

variable (hπ1 : ∀ a, π (tk om q a) = a) (hF : (Fb.map (aeval y).toRingHom).eval th = 0)

include hπ2 in
theorem p_dvd_of_reduction_eq_zero (hM : MDb k y Fs th Fb) (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb)
    (h : rd om q π κ y Fs th Fb hT hπ1 hF a = 0) : (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb) ∣ a := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  rcases subsingleton_or_nontrivial (A0k om q (κ + 1) Fs) with hs | hs
  · exact ⟨0, by rw [Subsingleton.elim g 0, map_zero, mul_zero]⟩
  have hFm : (LevelPolynomialLift om q (κ + 1) Fs Fb).Monic :=
    TeichmullerLiftMonic.teichmullerLift_monic p k om q Fs Fb (κ + 1) hM.2.2.2.1
  have hgr : AdjoinRoot.mk (LevelPolynomialLift om q (κ + 1) Fs Fb) g =
      AdjoinRoot.mk (LevelPolynomialLift om q (κ + 1) Fs Fb) (g %ₘ LevelPolynomialLift om q (κ + 1) Fs Fb) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨g /ₘ LevelPolynomialLift om q (κ + 1) Fs Fb,
      by linear_combination -(modByMonic_add_div g (LevelPolynomialLift om q (κ + 1) Fs Fb))⟩
  rw [hgr] at h ⊢
  have hG : aeval th ((g %ₘ LevelPolynomialLift om q (κ + 1) Fs Fb).map (rd0 om q π κ y Fs hT)) = 0 := by
    unfold rd at h
    rw [AdjoinRoot.lift_mk, ← eval₂_map] at h
    rwa [aeval_def]
  have hz : (g %ₘ LevelPolynomialLift om q (κ + 1) Fs Fb).map (rd0 om q π κ y Fs hT) = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero k⟮y⟯ th hne hG
    rw [PrimitiveElementIntegralModel.minpoly_eq hM, hM.2.2.2.1.degree_map,
      degree_eq_natDegree hM.2.2.2.1.ne_zero] at h1
    have h2 := degree_modByMonic_lt g hFm
    have h3 : ((g %ₘ LevelPolynomialLift om q (κ + 1) Fs Fb).map (rd0 om q π κ y Fs hT)).degree ≤
        (g %ₘ LevelPolynomialLift om q (κ + 1) Fs Fb).degree := degree_map_le
    have h4 : (LevelPolynomialLift om q (κ + 1) Fs Fb).degree ≤ (Fb.natDegree : WithBot ℕ) :=
      degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_Fk_le_natDegree om q Fs Fb (κ + 1)))
    exact lt_irrefl _ ((h1.trans h3).trans_lt (h2.trans_le h4))
  have hc : C (p : A0k om q (κ + 1) Fs) ∣ g %ₘ LevelPolynomialLift om q (κ + 1) Fs Fb :=
    (C_dvd_iff_dvd_coeff _ _).mpr (fun n => p_dvd_of_baseReduction_eq_zero om q π κ y Fs hT hπ2 _
      (by rw [← coeff_map, hz, coeff_zero]))
  obtain ⟨r', hr'⟩ := hc
  exact ⟨AdjoinRoot.mk _ r', by rw [hr', map_mul, AdjoinRoot.mk_C, map_natCast]⟩

include hπ2 in
theorem rd_eq_zero_iff_mem_span_prime (hM : MDb k y Fs th Fb) (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb) :
    rd om q π κ y Fs th Fb hT hπ1 hF a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)} := by
  rw [Ideal.mem_span_singleton]
  constructor
  · exact p_dvd_of_reduction_eq_zero om q π κ y Fs hT hπ2 th Fb hπ1 hF hM a
  · rintro ⟨b, rfl⟩
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

end WittLiftReductionKernel
end G
end PadicSections
