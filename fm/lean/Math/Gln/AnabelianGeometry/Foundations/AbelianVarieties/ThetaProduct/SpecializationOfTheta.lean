import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductIntegerCombinations

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem intLinearCombination_prod (T T' : ThetaVarietyData K Ω) {r : ℕ} (v : Fin r → ℤ) (X : Fin r → (ThetaVarietyData.prod T T').M) :
    (ThetaVarietyData.prod T T').intLinearCombination v X =
      ((T.intLinearCombination v fun j => (X j).1, T'.intLinearCombination v fun j => (X j).2) : T.M × T'.M) := by
  refine Prod.ext ?_ ?_
  · show (∑ j, (v j • (X j : T.M × T'.M))).1 = _
    exact map_sum (AddMonoidHom.fst T.M T'.M) (fun j => v j • (X j : T.M × T'.M)) Finset.univ
  · show (∑ j, (v j • (X j : T.M × T'.M))).2 = _
    exact map_sum (AddMonoidHom.snd T.M T'.M) (fun j => v j • (X j : T.M × T'.M)) Finset.univ

theorem isQuadraticUnitsFunction_mul₂ {M : Type} [AddCommGroup M] (Q Q' : M → Ωˣ) (hQ : IsQuadraticUnitsFunction Q) (hQ' : IsQuadraticUnitsFunction Q') :
    IsQuadraticUnitsFunction (fun x => Q x * Q' x) := by
  intro x a b c
  have e1 := congrArg (fun u : Ωˣ => (u : Ω)) (hQ x a b c)
  have e2 := congrArg (fun u : Ωˣ => (u : Ω)) (hQ' x a b c)
  simp only [Units.val_mul] at e1 e2
  ext
  simp only [Units.val_mul]
  linear_combination ((Q' (x + a + b + c) : Ω) * Q' (x + a) * Q' (x + b) * Q' (x + c)) * e1 +
    ((Q (x + a + b) : Ω) * Q (x + a + c) * Q (x + b + c) * Q x) * e2

theorem to_mul (s : Sp Ω) {a b a' b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨ha', rfl⟩ := h2
  exact ⟨mul_mem ha ha', by rw [← map_mul]; rfl⟩

variable (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
include hT hT'

theorem o7 : ∀ (r : ℕ) (X : Fin r → (ThetaVarietyData.prod T T').M),
    (∃ Q : (Fin r → ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ v, (ThetaVarietyData.prod T T').ϑ ((ThetaVarietyData.prod T T').intLinearCombination v X) / (Q v : Ω) ∈
      ⨆ j, (ThetaVarietyData.prod T T').fl (X j)) ∧
    ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∃ Q Q' : (Fin r → ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ IsQuadraticUnitsFunction Q' ∧
      ∀ v, s.SpecializesTo₂ ((ThetaVarietyData.prod T T').ϑ ((ThetaVarietyData.prod T T').intLinearCombination v X) / (Q v : Ω))
        ((ThetaVarietyData.prod T T').ϑ ((ThetaVarietyData.prod T T').intLinearCombination v fun j => (ThetaVarietyData.prod T T').red s (X j)) / (Q' v : Ω)) := by
  intro r X
  obtain ⟨⟨Q1, hQ1, e1⟩, s1⟩ := hT.o7 r fun j => (X j).1
  obtain ⟨⟨Q2, hQ2, e2⟩, s2⟩ := hT'.o7 r fun j => (X j).2
  refine ⟨⟨fun v => Q1 v * Q2 v, isQuadraticUnitsFunction_mul₂ Q1 Q2 hQ1 hQ2, fun v => ?_⟩, fun s hs => ?_⟩
  · rw [intLinearCombination_prod]
    show T.ϑ _ * T'.ϑ _ / ((Q1 v * Q2 v : Ωˣ) : Ω) ∈ ⨆ j, (T.fl (X j).1 ⊔ T'.fl (X j).2)
    rw [Units.val_mul, mul_div_mul_comm]
    exact IntermediateField.mul_mem _ ((iSup_mono (fun j => le_sup_left) : (⨆ j, T.fl (X j).1) ≤ ⨆ j, (T.fl (X j).1 ⊔ T'.fl (X j).2)) (e1 v))
      ((iSup_mono (fun j => le_sup_right) : (⨆ j, T'.fl (X j).2) ≤ ⨆ j, (T.fl (X j).1 ⊔ T'.fl (X j).2)) (e2 v))
  · obtain ⟨P1, P1', hP1, hP1', t1⟩ := s1 s hs
    obtain ⟨P2, P2', hP2, hP2', t2⟩ := s2 s hs
    refine ⟨fun v => P1 v * P2 v, fun v => P1' v * P2' v, isQuadraticUnitsFunction_mul₂ _ _ hP1 hP2, isQuadraticUnitsFunction_mul₂ _ _ hP1' hP2', fun v => ?_⟩
    rw [intLinearCombination_prod, intLinearCombination_prod]
    show s.SpecializesTo₂ (T.ϑ _ * T'.ϑ _ / ((P1 v * P2 v : Ωˣ) : Ω)) (T.ϑ _ * T'.ϑ _ / ((P1' v * P2' v : Ωˣ) : Ω))
    rw [Units.val_mul, Units.val_mul, mul_div_mul_comm, mul_div_mul_comm]
    exact to_mul s (t1 v) (t2 v)

end ThetaProductIntegerCombinations

end PadicSections.G.ThetaVarieties
