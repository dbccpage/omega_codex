import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.CongruentToConstant
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.PrimitiveConstant
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.IntegralPowerBasis

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

def ConstantsToConstExtHom (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] :
    closureConstantSubfield ka K →+* ConstantFieldCompositum₃ ka K where
  toFun := ConstantInConstExt ka K
  map_one' := Subtype.ext rfl
  map_mul' := fun _ _ => Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' := fun _ _ => Subtype.ext rfl

theorem constantsToConstExtHom_apply {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (c : closureConstantSubfield ka K) : ConstantsToConstExtHom ka K c = ConstantInConstExt ka K c := rfl

theorem valuation_sub_constant_sum_lt_one {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (W : ValuationSubring (ConstantFieldCompositum₃ ka K)) (p : K[X]) (hpV : ∀ i, algebraMap K (ConstantFieldCompositum₃ ka K) (p.coeff i) ∈ W)
    (b : closureConstantSubfield ka K) (c : ℕ → closureConstantSubfield ka K)
    (hc : ∀ i, W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) (p.coeff i) - ConstantInConstExt ka K (c i)) < 1) :
    W.valuation (∑ i ∈ Finset.range (p.natDegree + 1),
        algebraMap K (ConstantFieldCompositum₃ ka K) (p.coeff i) * ConstantInConstExt ka K b ^ i -
      ConstantInConstExt ka K (∑ i ∈ Finset.range (p.natDegree + 1), c i * b ^ i)) < 1 := by
  have e : ConstantInConstExt ka K (∑ i ∈ Finset.range (p.natDegree + 1), c i * b ^ i) =
      ∑ i ∈ Finset.range (p.natDegree + 1), ConstantInConstExt ka K (c i) * ConstantInConstExt ka K b ^ i := by
    rw [← constantsToConstExtHom_apply, map_sum]
    simp only [map_mul, map_pow, constantsToConstExtHom_apply]
  rw [e, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
  rw [← sub_mul, map_mul]
  have hb : W.valuation (ConstantInConstExt ka K b ^ i) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]; exact W.pow_mem (constantInConstExt_mem_valuationSubring W b) _
  calc _ ≤ W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) (p.coeff i) - ConstantInConstExt ka K (c i)) * 1 :=
        mul_le_mul_right hb _
    _ < 1 := by rw [mul_one]; exact hc i

end G
end PadicSections

end

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem valuationSubring_le_of_constant_congruence {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hKc : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) (V : HPlace ka K)
    [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)]
    (W1 W2 : ValuationSubring (ConstantFieldCompositum₃ ka K)) (h1 : W1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)
    (h2 : W2.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)
    (hH : ∀ a : K, a ∈ V.1 → ∀ c : closureConstantSubfield ka K,
      W2.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K c) < 1 →
      W1.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K c) < 1) : W1 ≤ W2 := by
  classical
  letI : Algebra V.1 (ConstantFieldCompositum₃ ka K) := ((algebraMap K (ConstantFieldCompositum₃ ka K)).comp (algebraMap V.1 K)).toAlgebra
  haveI : IsScalarTower V.1 K (ConstantFieldCompositum₃ ka K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic K (ConstantFieldCompositum₃ ka K) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.2 (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have hmemW : ∀ (W : ValuationSubring (ConstantFieldCompositum₃ ka K)), W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 →
      ∀ a : K, a ∈ V.1 → algebraMap K (ConstantFieldCompositum₃ ka K) a ∈ W := by
    intro W hW a ha
    rw [← ValuationSubring.mem_comap (f := algebraMap K (ConstantFieldCompositum₃ ka K)), hW]; exact ha
  refine valuationSubring_le_of_isIntegral_lt_one V.1 W1 W2 h1 h2 (fun z hz hz2 => ?_)
  obtain ⟨q, hqm, hq⟩ := hz
  set qK := q.map (algebraMap V.1 K)
  have hqK : aeval (z : AlgebraicClosure K) qK = 0 := by
    have e1 : aeval z qK = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hq
    have := Polynomial.aeval_algHom_apply (ConstantFieldCompositum₃ ka K).val z qK
    rw [e1, map_zero] at this
    exact this
  obtain ⟨b, hb, hzb⟩ := exists_constant_mem_adjoin_simple z.2
  obtain ⟨p, hpV, hpz⟩ := exists_coeff_mem_aeval_eq_of_monic hKc V.1 V.2.1 (isIntegral_closureConstantSubfield ⟨b, hb⟩) hzb qK (hqm.map _)
    (fun i => by rw [Polynomial.coeff_map]; exact (q.coeff i).2) hqK
  set b' : closureConstantSubfield ka K := ⟨b, hb⟩
  have hzsum : z = ∑ i ∈ Finset.range (p.natDegree + 1),
      algebraMap K (ConstantFieldCompositum₃ ka K) (p.coeff i) * ConstantInConstExt ka K b' ^ i := by
    apply Subtype.ext
    rw [← hpz, Polynomial.aeval_eq_sum_range]
    change _ = (ConstantFieldCompositum₃ ka K).val _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, map_pow]; rfl
  have hc2 : ∀ i, ∃ c : closureConstantSubfield ka K,
      W2.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) (p.coeff i) - ConstantInConstExt ka K c) < 1 :=
    fun i => exists_valuation_sub_constant_lt_one V W2 h2 _ (hpV i)
  choose c hc using hc2
  have hc1 : ∀ i, W1.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) (p.coeff i) - ConstantInConstExt ka K (c i)) < 1 :=
    fun i => hH _ (hpV i) _ (hc i)
  set γ := ∑ i ∈ Finset.range (p.natDegree + 1), c i * b' ^ i
  have n1 := valuation_sub_constant_sum_lt_one W1 p (fun i => hmemW W1 h1 _ (hpV i)) b' c hc1
  have n2 := valuation_sub_constant_sum_lt_one W2 p (fun i => hmemW W2 h2 _ (hpV i)) b' c hc
  rw [← hzsum] at n1 n2
  change W1.valuation (z - ConstantInConstExt ka K γ) < 1 at n1
  change W2.valuation (z - ConstantInConstExt ka K γ) < 1 at n2
  by_cases hγ : γ = 0
  · rw [hγ, show ConstantInConstExt ka K 0 = 0 from Subtype.ext rfl, sub_zero] at n1
    exact n1
  · exfalso
    have hv : W2.valuation (ConstantInConstExt ka K γ) = 1 := valuation_constantInConstExt W2 γ hγ
    have : W2.valuation (ConstantInConstExt ka K γ) < 1 := by
      have e : ConstantInConstExt ka K γ = z - (z - ConstantInConstExt ka K γ) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hz2 n2)
    rw [hv] at this
    exact lt_irrefl _ this

theorem valuationSubring_eq_of_constant_congruence {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hKc : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) (V : HPlace ka K)
    [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)]
    (W1 W2 : ValuationSubring (ConstantFieldCompositum₃ ka K)) (h1 : W1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)
    (h2 : W2.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)
    (hH : ∀ a : K, a ∈ V.1 → ∀ c : closureConstantSubfield ka K,
      W1.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K c) < 1 ↔
      W2.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K c) < 1) : W1 = W2 :=
  le_antisymm (valuationSubring_le_of_constant_congruence hKc V W1 W2 h1 h2 (fun a ha c => (hH a ha c).2))
    (valuationSubring_le_of_constant_congruence hKc V W2 W1 h2 h1 (fun a ha c => (hH a ha c).1))

end G
end PadicSections

end
