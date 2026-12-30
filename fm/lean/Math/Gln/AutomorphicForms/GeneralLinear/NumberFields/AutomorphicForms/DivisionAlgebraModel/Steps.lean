import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology

namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions SteinbergForms.Statement
variable (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k]

def St_model : Prop := Biquadratic k → ∀ n ≥ 3, {ℓ : ℕ | ℓ.Prime ∧ (∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → q v = ℓ) ∧ ∀ S : Finset (Pl k), (∀ v, v ∈ S ↔ (ℓ : 𝓞 k) ∈ v.asIdeal) →
  ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra k D), Admissible n k D ∧ Nonempty (Model n S D)}.Infinite
def St_form : Prop := ∀ n (S : Finset (Pl k)) (D : Type) [DivisionRing D] [Algebra k D] (X : Model n S D) (w : AwayPartTimesOrders n S → ℂ) (α : Pl k → Fin n → ℂ),
  Admissible n k D → (∀ v ∈ S, 2 ∉ v.asIdeal) → w ≠ 0 → Continuous w → (∀ δ y, w (X.r (ofD k D δ) * y) = w y) → (∀ z y, w (nu n S (blockScalarDiagonal n z) * y) = w y) →
  (∃ M, ∀ κ, Near Set.univ 0 M κ → ∀ y, w (y * nu n S κ) = w y) → (∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v (w ∘ nu n S) (α v) ∧ ∀ i, ‖α v i‖ = 1) →
  OnAlgebra fun v => Finset.univ.val.map (α v)

end GeneralLinearForms.JacquetLanglandsSteinberg
