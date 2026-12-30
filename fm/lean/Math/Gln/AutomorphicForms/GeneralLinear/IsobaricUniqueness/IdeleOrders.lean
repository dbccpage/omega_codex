import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.IsobaricUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def St_ord : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ ord : Pl k → (Ad k)ˣ → ℤ,
  (∀ v x y, ord v (x * y) = ord v x + ord v y) ∧ (∀ x, {v | ord v x ≠ 0}.Finite) ∧ IsOpen {x : (Ad k)ˣ | ∀ v, ord v x = 0} ∧
  (∀ (γ : 𝓞 k) (x : (Ad k)ˣ), γ ≠ 0 → (x : Ad k) = algebraMap k (Ad k) γ → ∀ v, ord v x = multiplicity v.asIdeal (Ideal.span {γ})) ∧
  (∀ (v : Pl k), ∀ h ∈ KO v 1, ∀ w, ord w (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1)) = 0) ∧
  ∀ (v : Pl k) (ϖ : (v.adicCompletion k)ˣ), Unif v ϖ → ∀ w,
    ord w (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1)) = if w = v then 1 else 0

end GeneralLinearForms.IsobaricUniqueness
