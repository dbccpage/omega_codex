import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFactorization

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ForcedZeros GeneralLinearForms.GammaMultiplicativity

def OrthogonalFormsNormalisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) θ ψ' (Mv : (Ad k)ˣ), InCuspidalClass f θ → InCuspidalClass f ψ' → IsModulus₂ {v} Mv → Lev {v} Mv θ → Lev {v} Mv ψ' → (∃ y, gv v y = 1 ∧ co 1 0 θ y ≠ 0) → (∃ y, gv v y = 1 ∧ co 1 0 ψ' y ≠ 0) →
  (∀ x, gv v x = 1 → TranslatedInnerProduct θ ψ' x = 0) → ∃ (S : Finset (Pl k)) (η : (Ad k)ˣ →* ℂ) (A : Sys k) (M₁ D : (Ad k)ˣ) (t' : Fin f.n → (Ad k)ˣ) (φ₁ ψ₁ : AdelicBoundedContinuous k f.n), v ∉ S ∧ IsChar η ∧ IsModulus₂ S M₁ ∧ IsDif D ∧
    Base 1 D (insert v S : Finset (Pl k)) t' ∧ (∀ i : Fin f.n, i.val + 1 = f.n → t' i = 1) ∧ In η (insert v S : Finset (Pl k)) A φ₁ ∧ In η (insert v S : Finset (Pl k)) A ψ₁ ∧ Lev {v}ᶜ M₁ φ₁ ∧ Lev {v}ᶜ M₁ ψ₁ ∧ Lev {v} Mv φ₁ ∧ Lev {v} Mv ψ₁ ∧
    IsSmoothVector₃ φ₁ ∧ co 1 0 φ₁ (dg t') ≠ 0 ∧ co 1 0 ψ₁ (dg t') ≠ 0 ∧ (∀ u ∉ insert v S, (A u).prod ≠ 0) ∧ satakeSystemTheory.Cusp (insert v S) A ∧ (∀ x, gv v x = 1 → TranslatedInnerProduct φ₁ ψ₁ x = 0) ∧
    ∀ (x : GL (Fin f.n) (v.adicCompletion k)) (cx : ℂ), (∀ z, gv v z = 1 → co 1 0 θ (z * finitePlaceEmbedding v x) = cx * co 1 0 θ z) → ∀ z, gv v z = 1 → co 1 0 φ₁ (z * finitePlaceEmbedding v x) = cx * co 1 0 φ₁ z ∧
    ∀ (x : GL (Fin f.n) (v.adicCompletion k)) (cx : ℂ), (∀ z, gv v z = 1 → co 1 0 ψ' (z * finitePlaceEmbedding v x) = cx * co 1 0 ψ' z) → ∀ z, gv v z = 1 → co 1 0 ψ₁ (z * finitePlaceEmbedding v x) = cx * co 1 0 ψ₁ z

end GeneralLinearForms.LocalZetaFunction
