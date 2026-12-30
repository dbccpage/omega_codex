import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.IwahoriHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation
variable {k : Type} [Field k] [NumberField k] {J : ℕ}
def K1F (u : Pl k) (M' : (Ad k)ˣ) (F : G k (J + 1) → ℂ) : Prop := (∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ y, F (y * finitePlaceEmbedding u x) = F y) ∧ Lev {u} M' F
def nt (u : Pl k) (J i : ℕ) : ℂ := (q u : ℂ) ^ (J - i) * (√(q u) : ℂ) ^ (i * (J + 1 - i))

def MirabolicHeckeKeepsCongruenceFixed : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (J : ℕ) ϖ (M' : (Ad k)ˣ) (i : ℕ) (F : G k (J + 1) → ℂ), Unif u ϖ → i ≤ J → ‖pv u M'.val‖ < 1 → K1F u M' F →
  K1F u M' (IwahoriHeckeOperator₇ u ϖ i F) ∧ IwahoriHeckeOperator₇ u ϖ i F ∈ spn {u} F
def MirabolicHeckeCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (J : ℕ) ϖ (i j : ℕ) (F : G k (J + 1) → ℂ), Unif u ϖ → i ≤ J → j ≤ J → (∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ y, F (y * finitePlaceEmbedding u x) = F y) →
  IwahoriHeckeOperator₇ u ϖ i (IwahoriHeckeOperator₇ u ϖ j F) = IwahoriHeckeOperator₇ u ϖ j (IwahoriHeckeOperator₇ u ϖ i F)
def ShintaniRecursionMirabolic : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (J : ℕ) (c : k) ϖ (F : G k (J + 1) → ℂ) y, IsUnramifiedCharacterOff c {u}ᶜ → Unif u ϖ → Continuous F → IsInvariantRationalUnipotentFromRow (J + 1) F →
  (∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ y, F (y * finitePlaceEmbedding u x) = F y) → gv u y = 1 → (∀ l, ¬ (Antitone l ∧ 0 ≤ l) → NormalizedWhittakerSequence u c ϖ F y l = 0) ∧
  ∀ l, Antitone l → 0 ≤ l → ∀ i ≤ J, NormalizedWhittakerSequence u c ϖ (IwahoriHeckeOperator₇ u ϖ i F) y l = nt u J i * ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), NormalizedWhittakerSequence u c ϖ F y (l + fun j => if j ∈ I then 1 else 0)
def CommutingOperatorsPieriGrowth : Prop := ∀ (J : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (Y : Type) (T : ℕ → Module.End ℂ V) (s : V →ₗ[ℂ] (Y → (Fin J → ℤ) → ℂ)) (ρ₀ ρ : ℝ),
  0 ≤ ρ₀ → ρ₀ < ρ → T 0 = 1 → (∀ i j, Commute (T i) (T j)) → (∀ ψ y μ, ¬ (Antitone μ ∧ 0 ≤ μ) → s ψ y μ = 0) →
  (∀ ψ y μ i, Antitone μ → 0 ≤ μ → i ≤ J → s (T i ψ) y μ = ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), s ψ y (μ + fun j => if j ∈ I then 1 else 0)) →
  (∀ ψ ≠ 0, ∀ τ : ℕ → ℂ, (∀ i ≤ J, T i ψ = τ i • ψ) → ∀ b : ℂ, ∑ i ∈ Finset.range (J + 1), (-1) ^ i * τ i * b ^ (J - i) = 0 → ‖b‖ ≤ ρ₀) →
  ∃ (N : ℕ) (e : Fin N → V), ∀ φ : V, ∃ (cf : (Fin J → ℤ) → Fin N → ℂ) (C : ℝ), (∀ μ r, 0 ≤ μ → ‖cf μ r‖ ≤ C * ρ ^ (∑ i, μ i)) ∧
    ∀ y μ, Antitone μ → 0 ≤ μ → s φ y μ = ∑ r, cf μ r * s (e r) y 0
def PieriSequenceVanishes : Prop := ∀ (J : ℕ) (e : ℕ → ℂ) (T : (Fin J → ℤ) → ℂ), (∀ l, ¬ (Antitone l ∧ 0 ≤ l) → T l = 0) →
  (∀ l, Antitone l → 0 ≤ l → ∀ i ≤ J, ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), T (l + fun j => if j ∈ I then 1 else 0) = e i * T l) → T 0 = 0 → ∀ l, T l = 0
def St_gH : Prop := ∀ (J : ℕ) (e : ℕ → ℂ) (b : ℂ), e 0 = 1 → b ≠ 0 → ∑ i ∈ Finset.range (J + 1), (-1) ^ i * e i * b ^ (J - i) = 0 → ∃ P : ℂ[X], ∀ T : (Fin J → ℤ) → ℂ, (∀ l, ¬ (Antitone l ∧ 0 ≤ l) → T l = 0) →
  (∀ l, Antitone l → 0 ≤ l → ∀ i ≤ J, ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), T (l + fun j => if j ∈ I then 1 else 0) = e i * T l) →
  (∀ j, auxiliaryTransform (P * (X - C b)) (fun i => T (e1 J i)) j = 0) ∧ auxiliaryTransform P (fun i => T (e1 J i)) 0 = b ^ (J - 1) * T 0
def St_gNz : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (J : ℕ) (c : k) ϖ (M' : (Ad k)ˣ) (ψ : G k (J + 1) → ℂ), c ≠ 0 → Unif u ϖ → IsCuspForm ψ → K1F u M' ψ → ∃ y l, gv u y = 1 ∧ NormalizedWhittakerSequence u c ϖ ψ y l ≠ 0
def St_gRay : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (u : Pl k) (J : ℕ) (c : k) ϖ (M' : (Ad k)ˣ) (φ₀ : G k (J + 1) → ℂ) (h : IsCuspForm φ₀) ψ (t : ℕ → ℂ), IsUnramifiedCharacterOff c {u}ᶜ → Unif u ϖ →
  ‖pv u M'.val‖ < 1 → InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ ψ → K1F u M' ψ → (∀ i ≤ J, IwahoriHeckeOperator₇ u ϖ i ψ = t i • ψ) → ∀ b : ℂ, b ≠ 0 → ∑ i ∈ Finset.range (J + 1), (-1) ^ i * (t i / nt u J i) * b ^ (J - i) = 0 →
  Ray u ⟨J + 1, J.succ_pos, φ₀, h⟩ b
def WhittakerGrowthOnFixedVectors : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (u : Pl k) (J : ℕ) (c : k) ϖ (M' : (Ad k)ˣ) (E ρ : ℝ) (φ₀ : G k (J + 1) → ℂ) (h : IsCuspForm φ₀) φ, IsUnramifiedCharacterOff c {u}ᶜ → Unif u ϖ →
  ‖pv u M'.val‖ < 1 → 0 ≤ E → Rb k E → (⟨J + 1, J.succ_pos, φ₀, h⟩ : Form k).IsTemperedAtAlmostAllPlaces → q u ^ E < ρ → InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ → K1F u M' φ →
  ∃ (N : ℕ) (e : Fin N → G k (J + 1) → ℂ) (cf : (Fin J → ℤ) → Fin N → ℂ) (C : ℝ), (∀ r, e r ∈ spn {u} φ ∧ InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ (e r) ∧ K1F u M' (e r)) ∧ (∀ μ r, 0 ≤ μ → ‖cf μ r‖ ≤ C * ρ ^ (∑ i, μ i)) ∧
    ∀ y, gv u y = 1 → ∀ μ, Antitone μ → 0 ≤ μ → NormalizedWhittakerSequence u c ϖ φ y μ = ∑ r, cf μ r * co c 0 (e r) y

end GeneralLinearForms.EigenvectorFromZeros
