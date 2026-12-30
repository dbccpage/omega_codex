import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def op1 (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (P : MvPolynomial (Fin m) ℂ) (F : G k (m + 1) → ℂ) : G k (m + 1) → ℂ := pe (fun i : Fin m => ep v ϖ (i.val + 1)) P F
def op2 (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (F : G k (m + 1) → ℂ) : G k (m + 1) → ℂ :=
  peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P F
def opQ (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) (F : G k (m + 1) → ℂ) : G k (m + 1) → ℂ := fun x => Q.sum fun j e => e * F (x * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)))
def EsL (i : ℕ) (s : (Fin m → ℤ) × (Fin m → ℤ) → ℂ) : (Fin m → ℤ) × (Fin m → ℤ) → ℂ := fun l => ElementaryShiftOnSequences i (fun x => s (x, l.2)) l.1
def EsR (i : ℕ) (s : (Fin m → ℤ) × (Fin m → ℤ) → ℂ) : (Fin m → ℤ) × (Fin m → ℤ) → ℂ := fun l => ElementaryShiftOnSequences i (fun x => s (l.1, x)) l.2
structure PlacePolynomialChoice (v : Pl k) (S T : Finset (Pl k)) (u₁ u₂ u₃ : Pl k) (p p' f₂ f₃ : ℕ) (P₁ : MvPolynomial (Fin m) ℂ) (d₁ : ℕ) (P₂ : MvPolynomial (Fin m ⊕ Fin m) ℂ) (d₂ : ℕ) : Prop where
  vT : v ∈ T ∧ u₂ ∈ T ∧ u₃ ∈ T ∧ v ≠ u₂ ∧ v ≠ u₃ ∧ u₂ ≠ u₃
  u1 : u₁ ∉ S
  pp : p.Prime ∧ p'.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal ∧ ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal ∨ (p' : 𝓞 k) ∈ u.asIdeal → u ∈ T
  qq : 0 < f₂ ∧ 0 < f₃ ∧ q u₂ = (p' : ℝ) ^ f₂ ∧ q u₃ = (p' : ℝ) ^ f₃
  h1 : MvPolynomial.IsWeightedHomogeneous (fun i : Fin m => i.val + 1) P₁ d₁
  z1 : ∀ β : Fin m → ℂ, MvPolynomial.eval (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1)) P₁ = 0 ↔ ¬ Function.Injective β
  n2 : P₂ ≠ 0
  h2 : MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun i : Fin m => (i.val + 1) * f₂) fun i : Fin m => (i.val + 1) * f₃) P₂ d₂
  z2 : ∀ (β β' : Fin m → ℂ) (t : ℂ), (∃ i j, i ≠ j ∧ β i = t ^ f₂ * β j) → (∃ i j, i ≠ j ∧ β' i = t ^ f₃ * β' j) →
    MvPolynomial.eval (Sum.elim (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1)) fun i : Fin m => (Finset.univ.val.map β').esymm (i.val + 1)) P₂ = 0

def ExistsPlacePolynomialChoice : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) (S : Finset (Pl k)), 1 < Module.finrank ℚ k → ∃ (S₂ T : Finset (Pl k)) (u₀ u₁ u₂ u₃ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (c : k) (p p' f₂ f₃ : ℕ) (P₁ : MvPolynomial (Fin m) ℂ) (d₁ : ℕ) (P₂ : MvPolynomial (Fin m ⊕ Fin m) ℂ) (d₂ : ℕ),
  S ⊆ S₂ ∧ T ⊆ S₂ ∧ u₀ ∈ S₂ ∧ u₀ ∉ T ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀ ∧ IsUnramifiedCharacterOff c (↑S₂ \ ↑T) ∧ ‖pv u₀ (algebraMap k (Ad k) c) - 1‖ < 1 ∧ PlacePolynomialChoice (m := m) v S₂ T u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂
def St_opc : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v u₁ u₂ u₃ : Pl k) ϖ ϖ₁ ϖ₂ ϖ₃ P₁ P₂ Q (F : G k (m + 1) → ℂ), Unif v ϖ → Unif u₂ ϖ₂ → Unif u₃ ϖ₃ → v ≠ u₁ → v ≠ u₂ → v ≠ u₃ → u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → IsSmallerCompactInvariant v F → IsSmallerCompactInvariant u₂ F → IsSmallerCompactInvariant u₃ F →
  op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ F)) = op2 u₂ u₃ ϖ₂ ϖ₃ P₂ (op1 v ϖ P₁ (opQ u₁ ϖ₁ Q F)) ∧
  op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ F)) = opQ u₁ ϖ₁ Q (op1 v ϖ P₁ (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ F))
def TranslateSumWeightVector : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S T u₀ δ ϖ₀ M (a : Sys k) (l : ℝ) (Θ Θβ : G k (J + 1 + 1) → ℂ) aw (μ : G k (J + 1 + 1) →₀ ℂ), PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw → IsSupportedOnEmbeddedSubgroup T μ → (∀ u ∉ S, (0 : ℂ) ∉ a u ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ l) →
  ∃ aw', WeightedWhittakerHypotheses c S a l (act μ Θ) Θβ aw'
def St_p2n : Prop := ∀ (m : ℕ) (P₂ : MvPolynomial (Fin m ⊕ Fin m) ℂ), P₂ ≠ 0 → ∃ l : (Fin m → ℤ) × (Fin m → ℤ), peL (L2 m) (Sum.elim (fun i : Fin m => EsL (i.val + 1)) fun i : Fin m => EsR (i.val + 1)) P₂ (fun x => d0 x.1 * d0 x.2) l ≠ 0
def St_wd : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) c S T u₀ δ ϖ₀ M (a : Sys k) (Θ Θβ : G k (m + 1) → ℂ) aw v u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ ϖ ϖ₁ ϖ₂ ϖ₃ (Q : ℂ[X]), 0 < m → PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw → PlacePolynomialChoice v S T u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ →
  (∀ u ∉ S, (0 : ℂ) ∉ a u) → Unif v ϖ → Unif u₁ ϖ₁ → Unif u₂ ϖ₂ → Unif u₃ ϖ₃ → Q ≠ 0 →
  (∀ y ∈ CentreMirabolicLocus (insert u₁ S), gv v y = 1 → ∀ l, sq v ϖ c (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) y l = d0 l * co c 0 (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) y) ∧
  ∃ y ∈ CentreMirabolicLocus (insert u₁ S), gv v y = 1 ∧ co c 0 (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) y ≠ 0

end GeneralLinearForms.EigenvectorFromZeros
