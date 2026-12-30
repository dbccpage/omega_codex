import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ClassInnerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def dc (n : ℕ) (c : kˣ) : GL (Fin n) k := dg fun i => c ^ (n - 1 - i.val)
def auxiliaryTransform (P : ℂ[X]) (a : ℕ → ℂ) (j : ℕ) : ℂ := P.sum fun i c => c * a (j + i)
def e1 (n : ℕ) (j : ℤ) : Fin n → ℤ := fun i => if i.val = 0 then j else 0
def IsFixedByDiagonalUnits (v : Pl k) (Φ : G k n → ℂ) : Prop := ∀ t : (v.adicCompletion k)ˣ, Valued.v t.val = 1 → ∀ g, Φ (g * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = Φ g
def sq [AdeleTopologyProperties k] (v : Pl k) (c : k) (ϖ : (v.adicCompletion k)ˣ) (Φ : G k n → ℂ) (y : G k n) (j : ℕ) : ℂ :=
  co c 0 Φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j))) * √(q v) ^ (j * (n - 1))

def WhittakerCoefficientTranslate : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : kˣ) (φ : AdelicBoundedContinuous k n), IsInvariantRationalUnipotentFromRow n φ → ∀ p g, co c.val p φ g = co 1 p φ (rat (dc n c) * g)
def ExistsUnramifiedAdditiveCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), ∃ c : k, IsUnramifiedCharacterOff c {v}ᶜ
def St_ext : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c : k) (f : Form k) φ (α : ℂ) ϖ (P : ℂ[X]), α ≠ 0 → Unif v ϖ → InCuspidalClass f φ → IsFixedByDiagonalUnits v φ →
  (∀ y, gv v y = 1 → ∀ j, auxiliaryTransform (P * (X - C α)) (sq v c ϖ φ y) j = 0) → (∃ y, gv v y = 1 ∧ auxiliaryTransform P (sq v c ϖ φ y) 0 ≠ 0) → ClassHasWhittakerRay v c f α
def St_hrec : Prop := ∀ (n : ℕ) (b : Multiset ℂ) (s : (Fin n → ℤ) → ℂ), Pieri b s → s 0 = 1 → ∀ z ∈ b, ∃ P : ℂ[X],
  (∀ j, auxiliaryTransform (P * (X - C z)) (fun i => s (e1 n i)) j = 0) ∧ auxiliaryTransform P (fun i => s (e1 n i)) 0 ≠ 0
def RecurrentSequenceRationalSeries : Prop := ∀ (L : ℂ[X]) (a : ℕ → ℂ), L ≠ 0 → (∀ j, auxiliaryTransform L a j = 0) → ∃ (R : ℂ[X]) (ρ : ℝ), 0 < ρ ∧ ∀ x : ℂ, ‖x‖ < ρ →
  Summable (fun j => x ^ j * a j) ∧ L.reverse.eval x * ∑' j, x ^ j * a j = R.eval x
def St_min : Prop := ∀ (ι : Type) (a : ι → ℕ → ℂ) (L₀ : ℂ[X]), L₀ ≠ 0 → (∀ i j, auxiliaryTransform L₀ (a i) j = 0) → ∃ L : ℂ[X], L ≠ 0 ∧ (∀ i j, auxiliaryTransform L (a i) j = 0) ∧
  ∀ α, L.eval α = 0 → ∃ P : ℂ[X], (∀ i j, auxiliaryTransform (P * (X - C α)) (a i) j = 0) ∧ ∃ i, auxiliaryTransform P (a i) 0 ≠ 0
def St_lvl : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k), Eigen f → IsOpen {x | ∀ g, f.φ (g * finitePlaceEmbedding v x) = f.φ g} → ∃ φ', InCuspidalClass f φ' ∧
  (∀ μ : G k f.n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) → act μ f.φ = 0 → act μ φ' = 0) ∧ (∀ a, Sat v f.φ a → Sat v φ' a) ∧ ∀ i c, IsUOperatorEigenfunction v i f.φ c → IsUOperatorEigenfunction v i φ' c
def SphericalWhittakerShintaniFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c : k) (f : Form k) φ b ϖ, IsUnramifiedCharacterOff c {v}ᶜ → Unif v ϖ → InCuspidalClass f φ → Sat v φ b → ∃ s : (Fin f.n → ℤ) → ℂ, Pieri b s ∧ s 0 = 1 ∧
  (∀ y, gv v y = 1 → ∀ l, co c 0 φ (y * finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ y) ∧ ∃ y, gv v y = 1 ∧ co c 0 φ y ≠ 0
def St_U : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (M : (Ad k)ˣ) ϖ, Unif v ϖ → ‖pv v M.val‖ < 1 → ∃ υ : G k n →₀ ℂ, (∀ y ∈ υ.support, IsTrivialOffPlaces {v} y) ∧ (∀ F, Lev {v} M F → Lev {v} M (act υ F)) ∧
  ∀ φ : AdelicBoundedContinuous k n, IsInvariantRationalUnipotentFromRow n φ → Lev {v} M φ → ∀ y, gv v y = 1 → ∀ j : ℕ, co 1 0 (act υ φ) (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j))) = co 1 0 φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + 1))))
def St_rec : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ ϖ, Unif v ϖ → InCuspidalClass f φ → ∃ L : ℂ[X], L ≠ 0 ∧ ∀ y, gv v y = 1 → ∀ j, auxiliaryTransform L (sq v 1 ϖ φ y) j = 0
def CommonRecurrenceRoots : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ ϖ, Unif v ϖ → InCuspidalClass f φ → IsFixedByDiagonalUnits v φ → ∃ L : ℂ[X], L ≠ 0 ∧ (∀ y, gv v y = 1 → ∀ j, auxiliaryTransform L (sq v 1 ϖ φ y) j = 0) ∧
  ∀ α ≠ 0, L.eval α = 0 → Ray v f α
def WhittakerDualBasisExpansion : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (V : Submodule ℂ (G k f.n → ℂ)), FiniteDimensional ℂ V → (∀ ψ ∈ V, ψ = 0 ∨ InCuspidalClass f ψ) →
  ∃ (N : ℕ) (g : Fin N → G k f.n) (e : Fin N → G k f.n → ℂ), (∀ r, e r ∈ V) ∧ ∀ ψ ∈ V, ψ = ∑ r, co 1 0 ψ (g r) • e r

end GeneralLinearForms.RecurrencesAndSeparation
