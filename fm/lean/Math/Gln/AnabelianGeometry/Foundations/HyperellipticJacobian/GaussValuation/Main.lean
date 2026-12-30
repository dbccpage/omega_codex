import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.GaussValuationRing
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.GaussValuation.SquareRoots
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.GaussValuation.DominatingValuationRing
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.GaussValuation.QuadraticIrreducible
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.GaussValuation.ReductionMap

noncomputable section

open Polynomial PadicSections.J

namespace PadicSections
namespace K

universe u

theorem existsGaussValuationRing_holds : ExistsGaussValuationRing.{u} := by
  intro Om _ _ O fO g F _ _ C hG
  obtain ⟨hg, h2, hdegle, hsq, hdeg⟩ := hG
  have hns : ∀ b : FractionRing (IsLocalRing.ResidueField O)[X], b ^ 2 ≠ CoeffReductionToFractionField O fO := by
    intro b hb
    obtain ⟨s, hs⟩ := sqrt_of_frac (L := FractionRing (IsLocalRing.ResidueField O)[X])
      (fO.map (IsLocalRing.residue O)) b hb
    exact not_sq_of_squarefree_of_natDegree_pos _ s hsq (by omega) hs
  have : Fact (Irreducible (ReducedQuadratic O fO)) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two hns⟩
  have hsurj := (EvalAtCoordinates₂ O C.x C.y).rangeRestrict_surjective
  have hker : RingHom.ker (EvalAtCoordinates₂ O C.x C.y).rangeRestrict ≤ RingHom.ker (ReductionToAdjoinRoot O fO) := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    exact reductionToAdjoinRoot_eq_zero_of_eval_eq_zero O fO C.x C.y C.tr C.eq hns P (congrArg Subtype.val hP)
  have : (RingHom.ker (ReductionToAdjoinRoot O fO)).IsPrime := RingHom.ker_isPrime _
  have hPr : ((RingHom.ker (ReductionToAdjoinRoot O fO)).map (EvalAtCoordinates₂ O C.x C.y).rangeRestrict).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj hker
  have memP : ∀ Q, (EvalAtCoordinates₂ O C.x C.y).rangeRestrict Q ∈
      (RingHom.ker (ReductionToAdjoinRoot O fO)).map (EvalAtCoordinates₂ O C.x C.y).rangeRestrict ↔
        ReductionToAdjoinRoot O fO Q = 0 := by
    intro Q
    have hc := Ideal.comap_map_of_surjective _ hsurj (RingHom.ker (ReductionToAdjoinRoot O fO))
    rw [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker] at hc
    rw [← Ideal.mem_comap, hc, RingHom.mem_ker]
  obtain ⟨W, hA, hlt, heq⟩ := exists_valuationSubring_dominating_prime₂ (EvalAtCoordinates₂ O C.x C.y).range ((RingHom.ker (ReductionToAdjoinRoot O fO)).map
    (EvalAtCoordinates₂ O C.x C.y).rangeRestrict)
  have hpsiC : ∀ c : O, EvalAtCoordinates₂ O C.x C.y (Polynomial.C (Polynomial.C c)) =
      algebraMap Om F (c : Om) := by
    intro c
    simp [EvalAtCoordinates₂]
  refine ⟨W, ?_, ?_⟩
  · intro c
    constructor
    · intro hc
      by_contra hcO
      have hinv : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
      have hc0 : c ≠ 0 := fun h => hcO (h ▸ O.zero_mem)
      have hd : IsLocalRing.residue O ⟨c⁻¹, hinv⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
        intro hu
        obtain ⟨e, he⟩ := hu.exists_right_inv
        have he' : c⁻¹ * (e : Om) = 1 := congrArg Subtype.val he
        have hce : c = (e : Om) := by
          rw [← mul_right_inj' (inv_ne_zero hc0), he', inv_mul_cancel₀ hc0]
        exact hcO (hce ▸ e.2)
      have hPd := (memP (Polynomial.C (Polynomial.C ⟨c⁻¹, hinv⟩))).mpr (by
        simp [ReductionToAdjoinRoot, CoeffReductionToFractionField, hd])
      have hmemA : algebraMap Om F c⁻¹ ∈ W := hA ⟨_, hpsiC ⟨c⁻¹, hinv⟩⟩
      have hv := hlt _ hPd
      have hv' : W.valuation (algebraMap Om F c⁻¹) < 1 := by
        have hx : ((EvalAtCoordinates₂ O C.x C.y).rangeRestrict
            (Polynomial.C (Polynomial.C ⟨c⁻¹, hinv⟩)) : F) = algebraMap Om F c⁻¹ :=
          hpsiC ⟨c⁻¹, hinv⟩
        rwa [hx] at hv
      have hunit : IsUnit (⟨algebraMap Om F c⁻¹, hmemA⟩ : W) := by
        refine isUnit_iff_exists_inv.mpr ⟨(⟨algebraMap Om F c, hc⟩ : W), ?_⟩
        apply Subtype.ext
        change algebraMap Om F c⁻¹ * algebraMap Om F c = 1
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      have h1 := (W.valuation_eq_one_iff _).mp hunit
      exact absurd h1 (ne_of_lt hv')
    · intro hc
      exact hA ⟨_, hpsiC ⟨c, hc⟩⟩
  · rintro p q ⟨i, hi⟩
    have hsig : CoeffReductionToFractionField O p ≠ 0 ∨ CoeffReductionToFractionField O q ≠ 0 := by
      have hz : ∀ r : O[X], IsUnit (r.coeff i) → CoeffReductionToFractionField O r ≠ 0 := by
        intro r hr h0
        have h3 : r.map (IsLocalRing.residue O) = 0 :=
          IsFractionRing.injective _ (FractionRing (IsLocalRing.ResidueField O)[X])
            (by rw [map_zero]; exact h0)
        have h4 := congrArg (fun s => s.coeff i) h3
        simp only [coeff_map, coeff_zero] at h4
        exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hr h4
      rcases hi with hp | hq
      · exact Or.inl (hz p hp)
      · exact Or.inr (hz q hq)
    have hne : ReductionToAdjoinRoot O fO (Polynomial.C p + Polynomial.C q * X) ≠ 0 := by
      have hx : ReductionToAdjoinRoot O fO (Polynomial.C p + Polynomial.C q * X) =
          AdjoinRoot.mk (ReducedQuadratic O fO)
            (Polynomial.C (CoeffReductionToFractionField O p) + Polynomial.C (CoeffReductionToFractionField O q) * X) := by
        simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ReductionToAdjoinRoot, coe_eval₂RingHom,
          eval₂_C, eval₂_X, RingHom.comp_apply]
      rw [hx]
      exact adjoinRoot_mk_linear_ne_zero _ _ _ hsig
    have hnP := fun h => hne ((memP (Polynomial.C p + Polynomial.C q * X)).mp h)
    have h5 := heq _ hnP
    have hx : ((EvalAtCoordinates₂ O C.x C.y).rangeRestrict (Polynomial.C p + Polynomial.C q * X) : F) =
        aeval C.x (p.map (algebraMap O Om)) + aeval C.x (q.map (algebraMap O Om)) * C.y := by
      change EvalAtCoordinates₂ O C.x C.y (Polynomial.C p + Polynomial.C q * X) = _
      rw [EvalAtCoordinates₂, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X,
        coe_eval₂RingHom, evalRingHom_comp_eq_aeval_map, evalRingHom_comp_eq_aeval_map]
    rwa [hx] at h5

end K
end PadicSections

end
