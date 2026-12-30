import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.CubeRelationTranslation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RatioFieldMembership

open CharacterQuadraticProduct

theorem ratio_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type} [Field k] [Algebra K k]
    [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {r : ℕ} (P : Fin r → T.M)
    (u e : Fin r → ℤ) {n : ℕ} (z z' : Fin n → (Fin r → ℤ)) (hs : ∑ t, z t = ∑ t, z' t) :
    ((∏ t, T.ϑ (T.intLinearCombination (u + e + z t) P)) / ∏ t, T.ϑ (T.intLinearCombination (u + z t) P)) /
      ((∏ t, T.ϑ (T.intLinearCombination (u + e + z' t) P)) / ∏ t, T.ϑ (T.intLinearCombination (u + z' t) P)) ∈ ⨆ j, T.fl (P j) := by
  obtain ⟨Q, hQ, hq⟩ := (hT.o7 r P).1
  set F := ⨆ j, T.fl (P j)
  obtain ⟨qv, hqv, hqF⟩ : ∃ qv : (Fin r → ℤ) → Ω, (∀ v, T.ϑ (T.intLinearCombination v P) = qv v * (Q v : Ω)) ∧
      ∀ v, qv v ∈ F := ⟨fun v => T.ϑ (T.intLinearCombination v P) / (Q v : Ω), fun v =>
        (div_mul_cancel₀ _ (Q v).ne_zero).symm, hq⟩
  simp only [hqv, Finset.prod_mul_distrib]
  rw [mul_div_mul_comm, mul_div_mul_comm, mul_div_mul_comm]
  have hQ1 : ((∏ t, (Q (u + e + z t) : Ω)) / ∏ t, (Q (u + z t) : Ω)) /
      ((∏ t, (Q (u + e + z' t) : Ω)) / ∏ t, (Q (u + z' t) : Ω)) = 1 := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib, prod_translation_ratio_eq_of_sum_eq Q hQ u e z z' hs]
    apply div_self
    exact Finset.prod_ne_zero_iff.mpr fun t _ => div_ne_zero (Q _).ne_zero (Q _).ne_zero
  rw [hQ1, mul_one]
  refine div_mem (div_mem (prod_mem fun t _ => hqF _) (prod_mem fun t _ => hqF _))
    (div_mem (prod_mem fun t _ => hqF _) (prod_mem fun t _ => hqF _))

end RatioFieldMembership

end PadicSections.G.Mv
