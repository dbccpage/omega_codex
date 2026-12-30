import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.IntegralClosurePrimes

namespace PadicSections
namespace H

open PadicSections.B IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

theorem isDedekindDomain_integralClosure_place₃ : IsDedekindDomain (integralClosure P.1 F) :=
  IsIntegralClosure.isDedekindDomain P.1 F' F _

theorem LNormE_frac : IsFractionRing (integralClosure P.1 F) F :=
  IsIntegralClosure.isFractionRing_of_finite_extension P.1 F' F _

attribute [local instance] isDedekindDomain_integralClosure_place₃ LNormE_frac

def LNormE_v (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    HeightOneSpectrum (integralClosure P.1 F) :=
  ⟨LNormD_m P Q hQ, inferInstance, LNormD_ne_bot P Q hQ⟩

theorem LNormE_sub (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    ((LNormE_v P Q hQ).valuation F).valuationSubring = Q.1 := by
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ Q.2.2
  rintro x ⟨a, s, hs, rfl⟩
  have hs1 : Q.1.valuation (s : F) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (LNormD_le P Q hQ s)
  have hs2 : ¬ Q.1.valuation (s : F) < 1 := fun h => hs ((LNormD_mem_m P Q hQ s).2 h)
  have hs3 : Q.1.valuation (s : F) = 1 := le_antisymm hs1 (not_lt.1 hs2)
  apply Q.1.mul_mem _ _ (LNormD_le P Q hQ a)
  rw [← Q.1.valuation_le_one_iff, map_inv₀]
  change (Q.1.valuation (s : F))⁻¹ ≤ 1
  rw [hs3, inv_one]

theorem LNormE_equiv (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    ((LNormE_v P Q hQ).valuation F).IsEquiv Q.1.valuation :=
  (Valuation.isEquiv_iff_valuationSubring _ _).2 (by
    rw [LNormE_sub, ValuationSubring.valuationSubring_valuation])

theorem LNormE_alg (a : F') (ha : a ∈ P.1) :
    algebraMap F' F a = algebraMap (integralClosure P.1 F) F
      (algebraMap P.1 (integralClosure P.1 F) ⟨a, ha⟩) := by
  rw [← IsScalarTower.algebraMap_apply P.1 (integralClosure P.1 F) F,
    IsScalarTower.algebraMap_apply P.1 F' F]
  rfl

theorem algebraMap_mem_heightOne_valuationSubring₂ (v : HeightOneSpectrum (integralClosure P.1 F)) (a : F') (ha : a ∈ P.1) :
    algebraMap F' F a ∈ (v.valuation F).valuationSubring := by
  have h := v.valuation_le_one (K := F) (algebraMap P.1 (integralClosure P.1 F) ⟨a, ha⟩)
  rw [Valuation.mem_valuationSubring_iff, LNormE_alg P a ha]
  exact h

noncomputable def LNormE_Q (v : HeightOneSpectrum (integralClosure P.1 F)) : HPlace K F :=
  ⟨(v.valuation F).valuationSubring, fun c => by
      rw [IsScalarTower.algebraMap_apply K F' F]; exact algebraMap_mem_heightOne_valuationSubring₂ P v _ (P.2.1 c),
    by simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]; infer_instance⟩

theorem LNormE_res (v : HeightOneSpectrum (integralClosure P.1 F)) :
    LNormA_res (F' := F') (LNormE_Q P v) = P := by
  apply Subtype.ext
  symm
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ (LNormA_res (F' := F') (LNormE_Q P v)).2.2
  intro a ha
  exact (LNormA_mem_res _ a).2 (algebraMap_mem_heightOne_valuationSubring₂ P v a ha)

theorem LNormE_v_Q (v : HeightOneSpectrum (integralClosure P.1 F)) :
    LNormE_v P (LNormE_Q P v) (LNormE_res P v) = v := by
  apply HeightOneSpectrum.ext
  ext r
  change r ∈ LNormD_m P (LNormE_Q P v) (LNormE_res P v) ↔ _
  rw [LNormD_mem_m, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
  exact (Valuation.isEquiv_iff_val_lt_one.1
    (Valuation.isEquiv_valuation_valuationSubring (v.valuation F))).symm

theorem LNormE_Q_v (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    LNormE_Q P (LNormE_v P Q hQ) = Q :=
  Subtype.ext (LNormE_sub P Q hQ)

end

end H
end PadicSections
