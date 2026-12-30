import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeTermInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.ClosurePreservation
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem hp_inv {Γ : Type} (e : ℕ → (Γ → ℂ) → Γ → ℂ) (P : (Γ → ℂ) → Prop) (he : ∀ i F, P F → P (e i F))
    (hs : ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → Γ → ℂ), (∀ i, c i ≠ 0 → P (F i)) → P fun g => ∑ i, c i * F i g) (m j : ℕ) (F : Γ → ℂ) (hF : P F) : P (hp e m j F) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [hp]; exact hF
    | succ j =>
      rw [hp]
      have := hs (j + 1) (fun i => if i.val < m then (-1) ^ i.val else 0) (fun i => e (i.val + 1) (hp e m (j - i.val) F))
        (fun i _ => he _ _ (ih _ (by omega)))
      convert this using 3 with g i
      split_ifs <;> simp

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_inv2 := by
  intro _ c k _ _ m X x hx hΦ
  have cm : ∀ y : GL (Fin m) (X.v.adicCompletion k), x * uh (finitePlaceEmbedding X.v y) = uh (finitePlaceEmbedding X.v y) * x := fun y =>
    comm c (Or.inr (by rw [archComponent_adelicBlockEmbed, ((c k m).jF X.v y).1, map_one])) fun w => by
      by_cases hw : w = X.v
      · subst hw; exact Or.inl hx
      · exact Or.inr (by rw [localComponent_adelicBlockEmbed₂, ((c k m).jF X.v y).2.2 w hw, map_one])
  have hs : ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → G k (m + 1) → ℂ), (∀ i, c i ≠ 0 → ∀ g, F i (g * x) = F i g) →
      ∀ g, (∑ i, c i * F i (g * x)) = ∑ i, c i * F i g := fun n c F h g => Finset.sum_congr rfl fun i _ => by
    by_cases hc : c i = 0
    · rw [hc, zero_mul, zero_mul]
    · rw [h i hc]
  have h1 : ∀ i F, (∀ g, F (g * x) = F g) → ∀ g, ep X.v X.ϖ i F (g * x) = ep X.v X.ϖ i F g := fun i F hF g => by
    unfold ep hecke
    congr 1
    refine finsum_congr fun h => finsum_congr fun _ => ?_
    simp only [one_mul]
    rw [mul_assoc, cm, ← mul_assoc, hF]
  have h2 : ∀ i F, (∀ g, F (g * x) = F g) → ∀ g, ep' X.v X.ϖ i F (g * x) = ep' X.v X.ϖ i F g := fun i F hF g => by
    unfold ep' hecke
    congr 1
    refine finsum_congr fun h => finsum_congr fun _ => ?_
    simp only [one_mul]
    rw [mul_assoc, cm, ← mul_assoc, hF]
  intro g
  refine ⟨?_, ?_⟩
  · unfold Dat.A
    exact tsum_congr fun j => by rw [hp_inv _ (fun F => ∀ g, F (g * x) = F g) h1 hs m j X.Φ hΦ g]
  · unfold Dat.B
    congr 1
    exact tsum_congr fun j => by rw [mul_assoc g, cm, ← mul_assoc, hp_inv _ (fun F => ∀ g, F (g * x) = F g) h2 hs m j X.Φ hΦ]

end GeneralLinearForms.Proofs₂.HeckeTermInvariance
