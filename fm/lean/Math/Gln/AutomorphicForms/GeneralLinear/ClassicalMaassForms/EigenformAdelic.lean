import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.LocalCharactersTwists
import Gln.AutomorphicForms.GeneralLinear.Background.NonEigenformCuspForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def tw (u : ℝ) (F : G k n → ℂ) : G k n → ℂ := fun g => F g * exp (u * lnd g * I)
def FxT (T : Finset (Pl k)) (F : G k n → ℂ) : Prop := ∀ v ∈ T, ∀ x ∈ KO v n, ∀ g, F (g * finitePlaceEmbedding v x) = F g
def Good [AdeleTopologyProperties k] (P : Submodule ℂ (AdelicBoundedContinuous k n)) : Prop := IsClosed (P : Set (AdelicBoundedContinuous k n)) ∧ (∀ w ∈ P, ∀ y, RankinSelbergDefinitions.RightTranslationOperator₂ y w ∈ P) ∧
  ∀ w ∈ P, ∀ β : G k n → ℂ, Continuous β → HasCompactSupport β → ∀ w' : AdelicBoundedContinuous k n, (∀ g, w' g = ∫ y, β y * w (g * y) ∂Measure.haar) → w' ∈ P
end

def St_Etw : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (u : ℝ) (F : G k n → ℂ), (Continuous F → Continuous (tw u F)) ∧ (∀ g, ‖tw u F g‖ = ‖F g‖) ∧ tw (-u) (tw u F) = F ∧ (IsCuspForm F → IsCuspForm (tw u F)) ∧ (IsCuspidalFunction₂ F → IsCuspidalFunction₂ (tw u F)) ∧
  (∀ M, Lev Set.univ M F → Lev Set.univ M (tw u F)) ∧ ∀ v a, Sat v F a → Sat v (tw u F) (a.map (· * (q v : ℂ) ^ (-(u * I))))
def TwistFixedByPositiveScalars : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k), ∃ u : ℝ, IsPositiveScalarInvariant (tw u f.φ)
def St_Evm : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (M : (Ad k)ˣ), ∃ V : Submodule ℂ (AdelicBoundedContinuous k n), IsClosed (V : Set (AdelicBoundedContinuous k n)) ∧ ∀ φ, φ ∈ V ↔ IsBoundedCuspidalOfLevel M φ
def GoodSpaceTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (P : Submodule ℂ (AdelicBoundedContinuous k n)) (u : ℝ), Good P → ∃ P' : Submodule ℂ (AdelicBoundedContinuous k n), Good P' ∧ ∀ w w' : AdelicBoundedContinuous k n, ⇑w' = tw u w → (w' ∈ P' ↔ w ∈ P)
def ExistsKernelOfUnitLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (T : Finset (Pl k)) (w : G k n → ℂ) (g₀ : G k n), Continuous w → FxT T w → w g₀ ≠ 0 → ∃ M α, IsModulus₂ Set.univ M ∧ (∀ v ∈ T, ‖pv v M.val‖ = 1) ∧ KernelsHeckeCharacters.Ker M α ∧ cv α (cv α (cv α w)) ≠ 0
def EigenfunctionOfConvolutionCube : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (P : Submodule ℂ (AdelicBoundedContinuous k n)) (w : AdelicBoundedContinuous k n) M (α : G k n → ℝ), 0 < n → Good P → w ∈ P → IsCuspidalFunction₂ w → IsPositiveScalarInvariant w → IsModulus₂ Set.univ M → KernelsHeckeCharacters.Ker M α → cv α (cv α (cv α w)) ≠ 0 →
  ∃ (c : ℂ) (E : Submodule ℂ (AdelicBoundedContinuous k n)), c ≠ 0 ∧ FiniteDimensional ℂ E ∧ (∀ φ : AdelicBoundedContinuous k n, φ ∈ E ↔ φ ∈ P ∧ IsBoundedCuspidalOfLevel M φ ∧ cv α φ = c • ⇑φ) ∧ ∃ e ∈ E, ip w e ≠ 0
def GoodSpaceContainsCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (P : Submodule ℂ (AdelicBoundedContinuous k n)) (w : AdelicBoundedContinuous k n) M (α : G k n → ℝ), 0 < n → Good P → w ∈ P → IsCuspidalFunction₂ w → IsPositiveScalarInvariant w → IsModulus₂ Set.univ M → KernelsHeckeCharacters.Ker M α → cv α (cv α (cv α w)) ≠ 0 →
  ∃ g₀ ∈ P, IsBoundedCuspidalOfLevel M g₀ ∧ IsCuspForm (⇑g₀ : G k n → ℂ) ∧ (∀ u, ‖pv u M.val‖ = 1 → ∃ b, Sat u (⇑g₀ : G k n → ℂ) b) ∧ ip w g₀ ≠ 0

def IsUnramifiedEigenformExtending {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (T : Finset (Pl k)) (a : Pl k → Multiset ℂ) (w₁ : G k f.n → ℂ) (h : IsCuspForm w₁) (S : Finset (Pl k)) (b : Pl k → Multiset ℂ) (M : (Ad k)ˣ) (u : ℝ) : Prop :=
  Disjoint S T ∧ Par ⟨f.n, f.pos, w₁, h⟩ S b ∧ (∀ v ∈ T, b v = a v) ∧ IsModulus₂ Set.univ M ∧ Lev Set.univ M w₁ ∧ IsPositiveScalarInvariant (tw u f.φ) ∧ IsPositiveScalarInvariant (tw u w₁) ∧ ip (tw u f.φ) (tw u w₁) ≠ 0
def GoodSpaceContainsEigenform : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (T : Finset (Pl k)) (a : Pl k → Multiset ℂ) (P : Submodule ℂ (AdelicBoundedContinuous k f.n)) (w : AdelicBoundedContinuous k f.n), Good P → ⇑w = f.φ → w ∈ P → SatOn T f a →
  ∃ (w₁ : AdelicBoundedContinuous k f.n) (h : IsCuspForm (⇑w₁ : G k f.n → ℂ)) (S : Finset (Pl k)) (b : Pl k → Multiset ℂ) (M : (Ad k)ˣ) (u : ℝ), w₁ ∈ P ∧ IsUnramifiedEigenformExtending f T a w₁ h S b M u

end GeneralLinearForms.ClassicalMaassForms
