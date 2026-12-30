import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.ResidueFieldCardinality
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.FiniteExtensionFunctionField

noncomputable section

namespace PadicSections
namespace G

private theorem ratFunc_C_isAlgebraic {K : Type} [Field K] (c : K) :
    IsAlgebraic K (RatFunc.C c : RatFunc K) := by
  have : (RatFunc.C c : RatFunc K) = algebraMap K (RatFunc K) c := rfl
  rw [this]
  exact isAlgebraic_algebraMap c

theorem ratFunc_isFunField (F : Type) [Field F] : B.IsFunField F (RatFunc F) := by
  have hT : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
  have hX : ¬ ∃ c, (RatFunc.X : RatFunc F) = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hT (hc ▸ ratFunc_C_isAlgebraic c)
  refine ⟨⟨{RatFunc.X}, ?_⟩, ⟨RatFunc.X, hT, RatFunc.isAlgebraic_adjoin_simple_X' _ hX⟩, ?_⟩
  · rw [Finset.coe_singleton]
    exact RatFunc.adjoin_X
  · intro a ha
    by_contra hn
    refine RatFunc.transcendental_of_ne_C a ?_ ha
    rintro ⟨c, rfl⟩
    exact hn ⟨c, rfl⟩

theorem positiveDegreePowerIsFrobeniusPower_holds : PositiveDegreePowerIsFrobeniusPower := by
  intro p _ F _ _ _ C _ _ hfd u hu g hg
  haveI : FiniteDimensional (RatFunc F) C := hfd
  letI : Algebra F C := ((algebraMap (RatFunc F) C).comp (algebraMap F (RatFunc F))).toAlgebra
  haveI : IsScalarTower F (RatFunc F) C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hK := isFunField_algebraicClosure_of_finiteDimensional₂ (k := F) (L := RatFunc F) (M := C) (ratFunc_isFunField F)
  haveI := finite_algebraicClosure_of_isFunField (k := F) (L := RatFunc F) (M := C) (ratFunc_isFunField F)
  haveI := finite_residueField_below hK u hu
  haveI : CharP C p := charP_of_injective_algebraMap (algebraMap F C).injective p
  obtain ⟨Fr, hFk, hFr⟩ := exists_frobenius_algClosure_pow_card u 1
  have hFA : HE.FrobAt Fr u := ⟨hFk, by simpa only [pow_one] using hFr⟩
  obtain ⟨f, hf1, hq⟩ := card_residueField_below_eq_prime_pow p Fr u hFA
  obtain ⟨hgk, d, m, hd, hm, hgd⟩ := hg
  have hdf : 1 ≤ d * f := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨Fr, hFA, m, d * f, hm, hdf, (Fr ^ m)⁻¹ * g ^ (d * f),
    ⟨mul_apply_mem_valuationSubring_iff (inv_apply_mem_valuationSubring_iff (pow_apply_mem_valuationSubring_iff hFk m))
      (pow_apply_mem_valuationSubring_iff hgk _), ?_⟩, by rw [mul_inv_cancel_left]⟩
  intro a ha
  have h1 : u.valuation ((g ^ (d * f)) a - a ^ (p ^ (m * f))) < 1 := by
    have := valuation_pow_apply_sub_pow_lt_one (pow_apply_mem_valuationSubring_iff hgk d) (p ^ m) hgd f a ha
    simpa only [← pow_mul] using this
  have h2 : u.valuation ((Fr ^ m) a - a ^ (p ^ (m * f))) < 1 := by
    have := valuation_pow_apply_sub_pow_lt_one hFk _ hFA.2 m a ha
    rw [hq, ← pow_mul, mul_comm f m] at this
    exact this
  have e : (Fr ^ m) (((Fr ^ m)⁻¹ * g ^ (d * f)) a - a) =
      ((g ^ (d * f)) a - a ^ (p ^ (m * f))) - ((Fr ^ m) a - a ^ (p ^ (m * f))) := by
    rw [map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel_left]; ring
  rw [← valuation_apply_lt_one_iff_of_stabilizes₂ (pow_apply_mem_valuationSubring_iff hFk m), e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)

end G
end PadicSections

end
