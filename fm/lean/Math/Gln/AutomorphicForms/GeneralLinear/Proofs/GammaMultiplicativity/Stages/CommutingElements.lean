import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RestrictionType
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.FactorLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInitialStage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem lo0 {R : Type} [CommRing R] (h : 0 + n = n) (x : GL (Fin n) R) : lo h x = x := by
  refine Units.ext ?_
  ext a b
  rw [lo_val, dif_pos ⟨Nat.zero_le _, Nat.zero_le _⟩]
  rfl

theorem stage_zero_eq_right_translate (h : 0 + n = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : NormalizedBlockRestriction v h F g = fun x => F (x * g) := by
  funext x
  unfold NormalizedBlockRestriction
  rw [lo0]; simp

theorem relation_right_translate {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (rel : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0)
    (g₀ : GL (Fin n) (v.adicCompletion k)) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ)
    (hm : ∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x * finitePlaceEmbedding v g₀)) = 0) (g : GL (Fin n) (v.adicCompletion k)) : m.sum (fun x a => a * F (g * x * g₀)) = 0 := by
  have h1 := rel (m.mapDomain (· * g₀)) (fun g => by
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    simpa only [map_mul, mul_assoc] using hm g) g
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)] at h1
  simpa only [mul_assoc] using h1

theorem serL (hf : TruncatedOperatorFiniteSum) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {t : v.adicCompletion k} (ht : t ≠ 0) (e : ℤ) {Ψ : Mx n (v.adicCompletion k) → ℂ}
    (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (rel : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0)
    (hφ : HasLevelAlong v (finitePlaceEmbedding v) t φ) (c : ℂ) (h : ∀ g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ g = c * φ g) (x : GL (Fin n) (v.adicCompletion k)) :
    LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) F x = c * F x := by
  obtain ⟨m, -, hm⟩ := hf k v n μ t e ht Ψ hΨ
  have hF := lev_F rel hφ
  rw [hm _ (MonoidHom.id _) F hF x]
  have key : ∀ (H : Type) [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (g : H),
      (m - Finsupp.single 1 c).sum (fun y a => a * Φ (g * j y)) = m.sum (fun y a => a * Φ (g * j y)) - c * Φ g := by
    intro H _ j Φ g
    rw [Finsupp.sum_sub_index (fun _ _ _ => by ring), Finsupp.sum_single_index (by simp), map_one, mul_one]
  have h1 := rel (m - Finsupp.single 1 c) (fun g => by
    rw [key _ (finitePlaceEmbedding v) φ g, ← hm _ (finitePlaceEmbedding v) φ hφ g, h g, sub_self]) x
  have h2 := key _ (MonoidHom.id _) F x
  simp only [MonoidHom.id_apply] at h2 ⊢
  rw [h1] at h2
  exact (sub_eq_zero.1 h2.symm)

theorem mul_localEmbedding_comm (C : AdelicGLComponentProperties k n) {y₀ : G k n} (h0 : gv v y₀ = 1) (u : GL (Fin n) (v.adicCompletion k)) : y₀ * finitePlaceEmbedding v u = finitePlaceEmbedding v u * y₀ := by
  refine C.ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, (C.jF v u).1, mul_one, one_mul]
  · rw [map_mul, map_mul]
    by_cases e : w = v
    · subst e; rw [h0, mul_one, one_mul]
    · rw [(C.jF v u).2.2 w e, mul_one, one_mul]

theorem zs1 {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) : IsUnipotentTrivialColumns₂ (0 + 1) y := by
  refine ⟨h, fun a b hb hab => ?_⟩
  have : b ≤ a := by rw [Fin.le_def]; omega
  rw [h a b this, if_neg hab]

end GeneralLinearForms.Proofs₂.GammaInitialStage
