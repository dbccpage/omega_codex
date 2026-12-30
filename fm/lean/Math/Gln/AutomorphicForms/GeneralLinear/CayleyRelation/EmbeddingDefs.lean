import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.CayleyRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def AtS (σ : k →+* ℂ) (Q : ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜], ((InfinitePlace.mk σ).Completion ≃+* 𝕜) → Prop) : Prop :=
  (∀ e : (InfinitePlace.mk σ).Completion ≃+* ℝ, Q ℝ e) ∧ ∀ e : (InfinitePlace.mk σ).Completion ≃+* ℂ, Continuous e → (∀ x : k, e (algebraMap k _ x) = σ x) → Q ℂ e
def aS (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) (x : Mx n 𝕜) : Fin (n * n) → EE k :=
  MatrixZetaIntegrals.vec (Y * (1 + Matrix.of fun a c => uS σ (cc (x a c - (1 : Matrix (Fin n) (Fin n) 𝕜) a c))))
def pM (a c : Fin n) (B : Mx n 𝕜 → ℂ) (x : Mx n 𝕜) : ℂ := (fderiv ℝ B x (singleTerm₂ a c 1) - I * fderiv ℝ B x (singleTerm₂ a c RCLike.I)) / dd 𝕜

end GeneralLinearForms.CayleyRelation
