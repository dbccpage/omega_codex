import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.SmoothingKernels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms

section
variable {n : ℕ}
abbrev CompletionRealEquiv (τ : ℚ →+* ℂ) : Type := (InfinitePlace.mk τ).Completion ≃+* ℝ
def GaR (R : Set (Fin n)) (N : ℕ) (σ : SpecialLinearGroup (Fin n) ℤ) : Prop := ∀ a ∈ R, ∀ b, (N : ℤ) ∣ (σ.val - 1) a b
abbrev specialLinearIntToAdelic (σ : SpecialLinearGroup (Fin n) ℤ) : G ℚ n := rat (SpecialLinearGroup.mapGL ℚ σ)
def MemAdelicCongruenceGroup (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (g : G ℚ n) : Prop := 0 < (gr τ g).val.det ∧
  ∀ v, gv v g ∈ KO v n ∧ ∀ a ∈ R, ∀ b, ‖((gv v g).val - 1) a b‖ ≤ ‖(N : v.adicCompletion ℚ)‖
def IsAdelicExtensionByZero (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) (Φ : G ℚ n → ℂ) : Prop := IsInvariantRationalUnipotentFromRow n Φ ∧ (∀ y, MemAdelicCongruenceGroup τ R N y → Φ y = φ (gr τ y)) ∧
  ∀ g, (∀ γ, ¬ MemAdelicCongruenceGroup τ R N (rat γ * g)) → Φ g = 0
def CuR (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) : Prop := ∀ (σ : SpecialLinearGroup (Fin n) ℤ) i, 0 < i → i < n → ∀ g,
  ∫ x in Set.Icc (0 : Blk n i → ℝ) fun _ => N, φ (integralToRealGL σ * uni x * g) = 0
structure IsAdelicMaassFunction (j : GL (Fin n) ℝ →* G ℚ n) [AdeleTopologyProperties ℚ] (M : (Ad ℚ)ˣ) (l : Multiset ℂ) (Φ : G ℚ n → ℂ) : Prop where
  cont : Continuous Φ
  bdd : ∃ B, ∀ g, ‖Φ g‖ ≤ B
  cu : IsCuspidalFunction₂ Φ
  zi : IsPositiveScalarInvariant Φ
  lev : Lev Set.univ M Φ
  rot : IsSpecialOrthogonalInvariant j Φ
  inf : InfAt j Φ l
end

def St_q0 : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ), (∀ x : GL (Fin n) ℝ, gr τ (infinitePlaceEmbedding _ e x) = x ∧ ∀ v, gv v (infinitePlaceEmbedding _ e x : G ℚ n) = 1) ∧
  Continuous (gr τ : G ℚ n → GL (Fin n) ℝ) ∧ (∀ g : G ℚ n, (∀ v, gv v g = 1) → g = infinitePlaceEmbedding _ e (gr τ g)) ∧ (∀ κ : G ℚ n, gr τ κ = 1 ↔ glInfiniteComponent κ = 1) ∧
  (∀ (κ : G ℚ n) x, gr τ κ = 1 → Commute κ (infinitePlaceEmbedding _ e x)) ∧ (∀ γ : GL (Fin n) ℚ, gr τ (rat γ) = GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) ∧
  ∀ (g : G ℚ n) x, g * infinitePlaceEmbedding _ e x * g⁻¹ = infinitePlaceEmbedding _ e (gr τ g * x * (gr τ g)⁻¹)
def RationalScalarIsPositiveReal : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (x : ℝ), ∃ t : ℝˣ, 0 < t.val ∧ (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = infinitePlaceEmbedding _ e (blockScalarDiagonal n t)
def RationalIntegralBasisUnipotent : Prop := ∀ (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ), ∃ (s : ℝ) (b₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)), (s = 1 ∨ s = -1) ∧ (∀ b, b = b₀) ∧
  ∀ (n i : ℕ) (t : Blk n i → Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) → ℝ), (uni (fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p))) : G ℚ n) = infinitePlaceEmbedding _ e (uni fun p => s * t p b₀)
def St_q2 : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (Φ : G ℚ n → ℂ), (∀ l, InfAt (infinitePlaceEmbedding _ e) Φ l → ∀ τ', HasInfinitesimalCharacter τ' Φ l) ∧
  (IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) Φ → ∀ (w : InfinitePlace ℚ) (e' : w.Completion ≃+* ℝ), IsSpecialOrthogonalInvariant (infinitePlaceEmbedding w e') Φ)
def St_y1 : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (R : Set (Fin n)) (N : ℕ), MemAdelicCongruenceGroup τ R N 1 ∧ (∀ g h, MemAdelicCongruenceGroup τ R N g → MemAdelicCongruenceGroup τ R N h → MemAdelicCongruenceGroup τ R N (g * h)) ∧
  (∀ g, MemAdelicCongruenceGroup τ R N g → MemAdelicCongruenceGroup τ R N g⁻¹) ∧ (∀ x : GL (Fin n) ℝ, 0 < x.val.det → MemAdelicCongruenceGroup τ R N (infinitePlaceEmbedding _ e x)) ∧
  ∀ (M : (Ad ℚ)ˣ) κ, (∀ v, pv v M.val = N) → Near Set.univ 0 M κ → MemAdelicCongruenceGroup τ R N κ ∧ gr τ κ = 1
def St_y2 : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (γ : GL (Fin n) ℚ), N ≠ 0 →
  (MemAdelicCongruenceGroup τ R N (rat γ) ↔ ∃ σ, γ = SpecialLinearGroup.mapGL ℚ σ ∧ GaR R N σ)
def St_ext : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ), N ≠ 0 → (∀ σ, GaR R N σ → ∀ g, φ (integralToRealGL σ * g) = φ g) → ∃ Φ, IsAdelicExtensionByZero τ R N φ Φ
def St_loc : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ, IsAdelicExtensionByZero τ R N φ Φ →
  (∀ κ g : G ℚ n, MemAdelicCongruenceGroup τ R N κ → gr τ κ = 1 → Φ (g * κ) = Φ g) ∧ ∀ g : G ℚ n, ∃ (c₁ c₂ : ℂ) (x₁ x₂ : GL (Fin n) ℝ), ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ 1 ∧
    ∀ h, Φ (g * infinitePlaceEmbedding _ e h) = c₁ * pl φ (x₁ * h) + c₂ * pl φ (x₂ * h)
def AdelisationInfinitesimalCharacter : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ l, IsAdelicExtensionByZero τ R N φ Φ →
  InfAt (MonoidHom.id _) φ l → InfAt (infinitePlaceEmbedding _ e) Φ l
def AdelisationBoundedInvariant : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ, IsAdelicExtensionByZero τ R N φ Φ →
  ((∃ C, ∀ g, ‖φ g‖ ≤ C) → ∃ B, ∀ g, ‖Φ g‖ ≤ B) ∧ (IsSpecialOrthogonalInvariant (MonoidHom.id _) φ → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) Φ) ∧
  ((∀ (g o : GL (Fin n) ℝ) (t : ℝ), 0 < t → o.val = t • 1 → φ (g * o) = φ g) → IsPositiveScalarInvariant Φ) ∧ (∀ M : (Ad ℚ)ˣ, (∀ v, pv v M.val = N) → Lev Set.univ M Φ) ∧
  ((∃ x : GL (Fin n) ℝ, 0 < x.val.det ∧ φ x ≠ 0) → Φ ≠ 0)
def AdelisationContinuous : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ M, IsAdelicExtensionByZero τ R N φ Φ → IsSmoothOnRealGroup φ → Lev Set.univ M Φ → Continuous Φ
def AdelisationConstantTermDichotomy : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ, IsAdelicExtensionByZero τ R N φ Φ → Continuous Φ → ∀ i, 0 < i → i < n → ∀ g,
  (∀ x : Blk n i → Ad ℚ, Φ (uni x * g) = 0) ∨ ∃ σ y, MemAdelicCongruenceGroup τ R N y ∧ avg (fun x : Blk n i → Ad ℚ => Φ (uni x * g)) = avg fun x : Blk n i → Ad ℚ => Φ (specialLinearIntToAdelic σ * uni x * (specialLinearIntToAdelic σ)⁻¹ * y)
def AdelisationConstantTermOfCuspidal : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ, N ≠ 0 → IsAdelicExtensionByZero τ R N φ Φ → Continuous Φ → CuR N φ → ∀ i, 0 < i → i < n →
  ∀ σ y, MemAdelicCongruenceGroup τ R N y → avg (fun x : Blk n i → Ad ℚ => Φ (specialLinearIntToAdelic σ * uni x * (specialLinearIntToAdelic σ)⁻¹ * y)) = 0
def ClassicalCuspidalImpliesAdelic : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (τ : ℚ →+* ℂ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ, N ≠ 0 → IsAdelicExtensionByZero τ R N φ Φ → Continuous Φ → CuR N φ → IsCuspidalFunction₂ Φ
def ClassicalCuspFunctionProperties : Prop := ∀ (n N : ℕ) (φ : GL (Fin n) ℝ → ℂ), CuspFn N φ → (∀ σ, GaR Set.univ N σ → ∀ g, φ (integralToRealGL σ * g) = φ g) ∧ CuR N φ ∧ IsSpecialOrthogonalInvariant (MonoidHom.id _) φ ∧
  (∀ (g o : GL (Fin n) ℝ) (t : ℝ), 0 < t → o.val = t • 1 → φ (g * o) = φ g) ∧ ∃ x : GL (Fin n) ℝ, 0 < x.val.det ∧ φ x ≠ 0
def St_ad : Prop := ∀ [AdeleTopologyProperties ℚ] (n N : ℕ) l (φ : GL (Fin n) ℝ → ℂ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ), MaassFn N l φ → ∃ (M : (Ad ℚ)ˣ) (Φ : G ℚ n → ℂ), IsModulus₂ Set.univ M ∧ (∀ v, pv v M.val = N) ∧
  IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ ∧ Φ ≠ 0
def BoundedCuspidalSpaceFiniteDim : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) (E : Submodule ℂ (AdelicBoundedContinuous k n)), 0 < n → ∀ U ∈ 𝓝 (1 : G k n),
  (∀ φ ∈ E, IsCuspidalFunction₂ (⇑φ : G k n → ℂ) ∧ IsPositiveScalarInvariant (⇑φ : G k n → ℂ) ∧ ∀ y ∈ U, n2 (fun g => φ (g * y) - φ g) ≤ n2 (⇑φ : G k n → ℂ)) → FiniteDimensional ℂ E
def IsStableUnderCentreAndUnramified {k : Type} [Field k] [NumberField k] {n : ℕ} (M : (Ad k)ˣ) (P : Submodule ℂ (G k n → ℂ)) : Prop := ∀ Φ ∈ P, (∀ z, (fun g => Φ (g * blockScalarDiagonal n z)) ∈ P) ∧
  ∀ v y, ‖pv v M.val‖ = 1 → (fun g => Φ (g * finitePlaceEmbedding v y)) ∈ P
def BoundedLevelSubspaceStable : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) M (P : Submodule ℂ (G k n → ℂ)), IsModulus₂ Set.univ M → IsStableUnderCentreAndUnramified M P → ∃ E : Submodule ℂ (AdelicBoundedContinuous k n),
  (∀ φ, φ ∈ E ↔ IsBoundedCuspidalOfLevel M φ ∧ (⇑φ : G k n → ℂ) ∈ P) ∧ ∀ φ ∈ E, (∀ z, RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal n z) φ ∈ E) ∧ ∀ v ϖ, ‖pv v M.val‖ = 1 → Unif v ϖ → ∀ i ≤ n, ∃ ψ ∈ E, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ
def StableSpaceHasEigenform : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) M (P : Submodule ℂ (G k n → ℂ)) (Φ : AdelicBoundedContinuous k n), 0 < n → IsModulus₂ Set.univ M → IsStableUnderCentreAndUnramified M P →
  ∀ U ∈ 𝓝 (1 : G k n), (∀ φ : AdelicBoundedContinuous k n, IsBoundedCuspidalOfLevel M φ → (⇑φ : G k n → ℂ) ∈ P → ∀ y ∈ U, n2 (fun g => φ (g * y) - φ g) ≤ n2 (⇑φ : G k n → ℂ)) → IsBoundedCuspidalOfLevel M Φ → (⇑Φ : G k n → ℂ) ∈ P → Φ ≠ 0 →
  ∃ φ : G k n → ℂ, φ ∈ P ∧ IsCuspForm φ ∧ IsPositiveScalarInvariant φ ∧ Lev Set.univ M φ ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u φ a
def SphericalCuspFormOfAdelicMaass : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) M l (Φ : G ℚ n → ℂ), 0 < n → IsModulus₂ Set.univ M → l.sum = 0 → IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ → Φ ≠ 0 →
  ∃ φ : G ℚ n → ℂ, IsCuspForm φ ∧ (∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u φ a) ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) φ ∧ InfAt (infinitePlaceEmbedding _ e) φ l
def St_fS : Prop := ∀ N : ℕ, N ≠ 0 → ∃ S : Finset (Pl ℚ), ∀ v, (v ∈ S ↔ (N : 𝓞 ℚ) ∈ v.asIdeal) ∧ (v ∉ S → ‖(N : v.adicCompletion ℚ)‖ = 1)
def St_Cl : Prop := ClassicalForms.LastCl

end GeneralLinearForms.ClassicalMaassForms
