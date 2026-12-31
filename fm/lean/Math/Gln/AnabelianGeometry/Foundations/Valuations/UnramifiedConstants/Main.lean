import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.DiscretenessStatements
import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.IntegralInverseBound
import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.ClearingDenominators
import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.ParameterPowerBound

namespace PadicSections
namespace G

theorem uniformizerStaysParameter_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : UniformizerStaysParameter p ka E A := by
  intro hS W hW t ht hvt x hx hx0
  obtain ⟨hp, -, hch, -, hAC⟩ := id hS
  have : Fact p.Prime := ⟨hp⟩
  have : IsAlgClosed A := hAC.isAlgClosed
  have : Algebra.IsAlgebraic E A := hAC.isAlgebraic
  have : CharP E p := charP_of_injective_algebraMap (algebraMap ka E).injective p
  have : CharP A p := charP_of_injective_algebraMap (algebraMap E A).injective p
  obtain ⟨ht0, hU⟩ := ht
  set T := W.valuation (algebraMap E A t) with hTd
  have hT0 : T ≠ 0 := by rw [hTd]; simpa using ht0
  obtain ⟨N, hN, hres⟩ := exists_valuation_frobenius_sub_lt_one p ka E A hS W hW
  have hSW : ∀ u ∈ IntegralBaseElements (E := E) W, u ∈ W := by
    rintro _ ⟨u, rfl, hu⟩
    exact (ValuationSubring.valuation_le_one_iff _ _).1 hu
  have hTS : ∀ u ∈ IntegralBaseElements (E := E) W, ∃ N : ℕ, 1 ≤ N ∧ W.valuation (u ^ (p ^ N) - u) < 1 ∧
      ∃ w ∈ IntegralBaseElements (E := E) W, u ^ (p ^ N) - u = algebraMap E A t * w := by
    rintro _ ⟨u, rfl, hu⟩
    have hlt := hres u ((ValuationSubring.valuation_le_one_iff _ _).1 hu)
    refine ⟨N, hN, hlt, algebraMap E A ((u ^ (p ^ N) - u) / t), ⟨_, rfl, ?_⟩, ?_⟩
    · rw [map_div₀, map_div₀, ← hTd, div_le_one₀ (pos_iff_ne_zero.2 hT0)]
      by_cases he : u ^ (p ^ N) - u = 0
      · rw [he, map_zero, map_zero]; exact zero_le
      obtain ⟨k, hk⟩ := hU _ he
      have hlt' : W.valuation (algebraMap E A (u ^ (p ^ N) - u)) < 1 := by
        rwa [map_sub, map_pow]
      rw [hk] at hlt' ⊢
      exact zpow_le_self_of_zpow_lt_one hT0 hlt' hvt
    · rw [← map_mul, mul_div_cancel₀ _ ht0, map_sub, map_pow]
  have hset : ({a | IsFrobeniusPeriodicConstant p A a} ∪ ((∅ : Finset A) : Set A)) = FrobeniusPeriodicElements p := by
    ext a; simp [FrobeniusPeriodicElements, IsFrobeniusPeriodicConstant]
  have hx2 : x ∈ IntermediateField.adjoin E (FrobeniusPeriodicElements p) := by rw [← hset]; exact hx
  have hx3 : x ∈ Algebra.adjoin E (FrobeniusPeriodicElements p) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y _ => Algebra.IsAlgebraic.isAlgebraic (R := E) y)]
    exact hx2
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_subringAdjoinFrobeniusPeriodic (p := p) W ht0 hvt hU hx3
  have hr0 : algebraMap E A t ^ M * x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using ht0)) hx0
  obtain ⟨n, hn⟩ := exists_pow_lt_valuation_of_isIntegral_inv W ht0 hvt hU hr0
    (Algebra.IsAlgebraic.isAlgebraic (R := E) (algebraMap E A t ^ M * x)⁻¹).isIntegral
  obtain ⟨k, hk⟩ := exists_valuation_eq_pow_of_pow_lt W (IntegralBaseElements (E := E) W) (algebraMap E A t) hTS hSW hvt n _ hM hn
  refine ⟨(k : ℤ) - M, ?_⟩
  rw [zpow_sub₀ hT0, zpow_natCast, zpow_natCast, ← hk, map_mul, map_pow, ← hTd,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hT0)]

end G
end PadicSections
