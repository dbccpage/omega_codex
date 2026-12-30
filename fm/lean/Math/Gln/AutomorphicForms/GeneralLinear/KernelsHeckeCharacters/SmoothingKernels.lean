import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.KernelsHeckeCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
structure Ker (M : (Ad k)ˣ) (α : G k m → ℝ) : Prop where
  cont : Continuous α
  cpt : HasCompactSupport α
  pos : 0 < α 1 ∧ ∀ y, 0 ≤ α y
  inv : ∀ y, α y⁻¹ = α y
  lev : ∀ z y, Near Set.univ 0 M z → α (z * y) = α y
  fin : ∀ y, α y ≠ 0 → Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)
  dif : ∀ N : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ (u : GL (Fin m) (EE k)) y, ‖u.val - 1‖ ≤ δ →
    |∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℝ) * α ((jE u ^ j)⁻¹ * y)| ≤ C * ‖u.val - 1‖ ^ N
end

def St_ker : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ), ∀ U ∈ 𝓝 (1 : G k m), ∃ M α, IsModulus₂ Set.univ M ∧ Ker M α ∧ Function.support α ⊆ U
def KernelConvolutionProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) M (α : G k m → ℝ) (F : G k m → ℂ), Ker M α → Continuous F → Continuous (cv α F) ∧
  Lev Set.univ M (cv α F) ∧ (IsCuspidalFunction₂ F → IsCuspidalFunction₂ (cv α F)) ∧ (IsPositiveScalarInvariant F → IsPositiveScalarInvariant (cv α F)) ∧ True ∧
  ∀ v ϖ, Unif v ϖ → ∀ i ≤ m, (∀ x ∈ KO v m, ∀ g, F (g * finitePlaceEmbedding v x) = F g) →
    cv α (hecke v (blockScalarDiagonal i ϖ) F) = hecke v (blockScalarDiagonal i ϖ) (cv α F)
def GodementBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) M (α : G k m → ℝ), 0 < m → Ker M α → ∃ C : ℝ, ∀ F : G k m → ℂ, Continuous F → IsCuspidalFunction₂ F → IsPositiveScalarInvariant F →
  ∀ g, ‖cv α F g‖ₑ ≤ ENNReal.ofReal C * ∫⁻ g, ‖F g‖ₑ ∂mu0 k m
def St_sa2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : G k m → ℂ) (φ : AdelicBoundedContinuous k m), 0 < m → Continuous F → IsInvariantRationalUnipotentFromRow m F → IsPositiveScalarInvariant F → Integrable F (mu0 k m) →
  IsInvariantRationalUnipotentFromRow m φ → IsPositiveScalarInvariant φ → (∀ y, ∫ g, F (g * y) * φ (g * y) ∂mu0 k m = ∫ g, F g * φ g ∂mu0 k m) ∧
    (∫ g, ‖φ g‖ ^ 2 ∂mu0 k m = 0 → φ = 0) ∧ ∀ M α, Ker M α → ∫ g, cv α F g * φ g ∂mu0 k m = ∫ g, F g * cv α φ g ∂mu0 k m
def St_nz : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : G k m → ℂ) g, Continuous F → F g ≠ 0 → ∃ U ∈ 𝓝 (1 : G k m), ∀ M α, Ker M α →
  Function.support α ⊆ U → cv α (cv α (cv α F)) g ≠ 0
def JointHeckeEigenformExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (_ : 0 < m) M (E : Submodule ℂ (AdelicBoundedContinuous k m)), FiniteDimensional ℂ E → E ≠ ⊥ → IsModulus₂ Set.univ M → (∀ φ ∈ E, IsBoundedCuspidalOfLevel M φ) →
  (∀ φ ∈ E, (∀ z, RightTranslationOperator₂ (blockScalarDiagonal m z) φ ∈ E) ∧ ∀ v ϖ, ‖pv v M.val‖ = 1 → Unif v ϖ → ∀ i ≤ m, ∃ ψ ∈ E, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ) →
  ∃ φ ∈ E, IsCuspForm (⇑φ : G k m → ℂ) ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑φ : G k m → ℂ) a

end GeneralLinearForms.KernelsHeckeCharacters
