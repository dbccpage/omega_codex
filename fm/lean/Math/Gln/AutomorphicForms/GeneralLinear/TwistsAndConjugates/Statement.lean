import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.TwistsAndConjugates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def UniformiserAndDetCompatibility : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (v : Pl k), (∃ ϖ, Unif v ϖ) ∧
  (∀ h : GL (Fin n) (v.adicCompletion k),
    (blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h)) : G k 1) = finitePlaceEmbedding v (blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det h))) ∧
  (∀ t : (v.adicCompletion k)ˣ, (finitePlaceEmbedding v (blockScalarDiagonal n t) : G k n) = blockScalarDiagonal n (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1))) ∧
  (∀ h ∈ KO v n, blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det h) ∈ KO v 1) ∧
  (∀ h ∈ KO v 1, blockScalarDiagonal n (Matrix.GeneralLinearGroup.det h) ∈ KO v n) ∧
  ∀ (φ : G k n → ℂ) (t : (v.adicCompletion k)ˣ), (∀ h ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v h) = φ g) →
    ∀ g, hecke v (blockScalarDiagonal n t) φ g = φ (g * finitePlaceEmbedding v (blockScalarDiagonal n t)) ∧ hecke v (blockScalarDiagonal 0 t) φ g = φ g
def St_one : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ f : Form k, ∀ v, Sat v f.φ {1}
def ConjugateFormExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k), ∃ g : Form k, ∀ v a, Sat v f.φ a → Sat v g.φ (a.map conj)
def St_det : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k), ∃ ω : Form k, ∀ v a, Sat v f.φ a → Sat v ω.φ {a.prod} ∧ ‖a.prod‖ = 1
def St_tw : Prop := ∀ (k : Type) [Field k] [NumberField k] (f χ : Form k), χ.n = 1 → ∃ g : Form k, ∀ v a z, Sat v f.φ a → Sat v χ.φ {z} →
  Sat v g.φ (a.map (· * z))

end GeneralLinearForms.TwistsAndConjugates
