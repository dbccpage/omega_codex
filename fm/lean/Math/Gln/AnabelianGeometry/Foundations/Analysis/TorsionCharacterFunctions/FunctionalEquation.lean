import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.AugmentationIdeal

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct
variable {l : ℕ} [Fact l.Prime] {g : ℕ} {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀]
structure FoxMatrixLiftData.X (D : FoxMatrixLiftData l g G G₀) : Prop where
  dp : ∀ H : Subgroup G₀, IsOpen (H : Set G₀) → ∀ N : ℕ, Dense {h : H | ∃ x ∈ H, ∃ p j : ℕ, D.Fr x p ∧ N < p ∧ 1 ≤ j ∧ (h : G₀) = x ^ j}
  fe : ∀ γ p (j : ℕ) t, D.Fr (D.π γ) p → 1 ≤ j → t ≠ 1 → tw (D.ρ (γ ^ j)) t = t →
    ∃ N : ℕ, 1 ≤ N ∧ (D.a (γ ^ j) t).det ^ N = (D.v (γ ^ j) t * (p : Kb l) ^ (j * (g - 1))) ^ N
def FoxMatrixLiftData.FoxRepresentationKernel (D : FoxMatrixLiftData l g G G₀) : Subgroup G := (MonoidHom.toHomUnits D.ρ).ker
def DotProductKernel (t : Tor l (T0 l g)) : Submodule (Kb l) (J g → Kb l) := LinearMap.ker (dotProductBilin (Kb l) (Kb l) (dd t))
abbrev DotProductKernelQuotient (t : Tor l (T0 l g)) : Type := DotProductKernel t ⧸ (Submodule.span (Kb l) {ct t}).comap (DotProductKernel t).subtype

private theorem torsion_twist_one (t : Tor l (T0 l g)) : tw (1 : Matrix (J g) (J g) ℤ_[l]) t = t := by
  unfold tw pb
  rw [one_mul]
  apply Subtype.ext
  ext x
  simp

private theorem foxMatrixLiftData_rho_eq_one (D : FoxMatrixLiftData l g G G₀) (γ : D.FoxRepresentationKernel) : D.ρ γ = 1 := by
  have h : (γ : G) ∈ (MonoidHom.toHomUnits D.ρ).ker := γ.2
  rw [MonoidHom.mem_ker] at h
  simpa using congrArg Units.val h

private theorem a_mul_eq_mul_a (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) (γ δ : D.FoxRepresentationKernel) :
    D.a ((γ : G) * δ) t = D.a γ t * D.a δ t := by
  rw [D.mul, foxMatrixLiftData_rho_eq_one D γ, torsion_twist_one]

private theorem mem_kernel_iff_dotProduct_eq_zero (t : Tor l (T0 l g)) (m : J g → Kb l) : m ∈ DotProductKernel t ↔ dd t ⬝ᵥ m = 0 := by
  simp [DotProductKernel, dotProductBilin]

private theorem action_mulVec_mem_kernel (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) (γ : D.FoxRepresentationKernel) (m : J g → Kb l) (hm : m ∈ DotProductKernel t) :
    D.a γ t *ᵥ m ∈ DotProductKernel t := by
  rw [mem_kernel_iff_dotProduct_eq_zero] at hm ⊢
  have h := D.hd γ t
  rw [foxMatrixLiftData_rho_eq_one D γ, torsion_twist_one] at h
  rw [Matrix.dotProduct_mulVec, h, hm]

def KernelActionMap (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) (γ : D.FoxRepresentationKernel) : DotProductKernel t →ₗ[Kb l] DotProductKernel t :=
  (Matrix.mulVecLin (D.a γ t)).restrict (fun m hm => action_mulVec_mem_kernel D t γ m hm)

private theorem span_comap_le_comap_kernelActionMap (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) (γ : D.FoxRepresentationKernel) :
    (Submodule.span (Kb l) {ct t}).comap (DotProductKernel t).subtype ≤
      ((Submodule.span (Kb l) {ct t}).comap (DotProductKernel t).subtype).comap (KernelActionMap D t γ) := by
  intro x hx
  simp only [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
  have h := D.hc γ t
  rw [foxMatrixLiftData_rho_eq_one D γ, torsion_twist_one] at h
  show D.a γ t *ᵥ (x : J g → Kb l) ∈ _
  rw [← hc, Matrix.mulVec_smul, h, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

def KernelQuotientActionMap (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) (γ : D.FoxRepresentationKernel) : DotProductKernelQuotient t →ₗ[Kb l] DotProductKernelQuotient t :=
  Submodule.mapQ _ _ (KernelActionMap D t γ) (span_comap_le_comap_kernelActionMap D t γ)

def KernelQuotientRepresentation (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) : Representation (Kb l) D.FoxRepresentationKernel (DotProductKernelQuotient t) where
  toFun γ := KernelQuotientActionMap D t γ
  map_one' := by
    apply Submodule.linearMap_qext
    ext x
    simp only [KernelQuotientActionMap, KernelActionMap, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    refine congrArg _ (Subtype.ext ?_)
    simp [D.one]
  map_mul' γ δ := by
    apply Submodule.linearMap_qext
    ext x
    simp only [KernelQuotientActionMap, KernelActionMap, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Subgroup.coe_mul, Module.End.mul_apply]
    refine congrArg _ (Subtype.ext ?_)
    show D.a ((γ : G) * δ) t *ᵥ (x : J g → Kb l) = D.a γ t *ᵥ (D.a δ t *ᵥ (x : J g → Kb l))
    rw [a_mul_eq_mul_a, Matrix.mulVec_mulVec]

def FoxMatrixLiftData.W (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) : Representation (Kb l) D.FoxRepresentationKernel (DotProductKernelQuotient t) := KernelQuotientRepresentation D t
def FoxMatrixLiftData.B (D : FoxMatrixLiftData l g G G₀) (t b c : Tor l (T0 l g)) := Representation.linHom ((D.W b).tprod (D.W c)) ((D.W t).tprod (D.W (b * c)))
def FoxMatrixLiftData.HasFoxDeterminantValue (D : FoxMatrixLiftData l g G G₀) (γ : G) (y : T0 l g) : Prop := ∀ t, (D.a γ t).det = D.v γ t * t.1 y
def FoxMatrixLiftData.K1 (D : FoxMatrixLiftData l g G G₀) : Prop := ∃ γ ∈ D.FoxRepresentationKernel, ¬ D.HasFoxDeterminantValue γ 0
def FoxMatrixLiftData.StableSubmoduleDichotomy (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) : Prop := t ≠ 1 ∧ ∀ N : Submodule (Kb l) (J g → Kb l), ct t ∈ N →
  (∀ γ ∈ D.FoxRepresentationKernel, ∀ m ∈ N, D.a γ t *ᵥ m ∈ N) → N ≤ DotProductKernel t ∨ N = ⊤
def RootOfUnityValueProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.X → ∀ γ ∈ D.FoxRepresentationKernel, ∃ y, D.HasFoxDeterminantValue γ y
def FunctionalEquationAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.K1 → ∃ f ∈ BoundedTorsionFunctionAlgebra l (T0 l g), f ≠ 0 ∧ ∀ t, f t ≠ 0 → D.StableSubmoduleDichotomy t
def CosetProjectionsInjectiveOrZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.X → D.K1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] H r (φ : Fin 3 → (T0 l g →+ (ι → ℤ_[l]))) (ψ : Fin 3 → Tor l (T0 l g)),
  (∀ i, IsStableCosetProjection D H r (φ i) (ψ i)) → Function.Injective (φ 0) → (∀ χ ∈ [φ 1, φ 2, φ 1 + φ 2], Function.Injective χ ∨ χ = 0) →
  ∃ f ∈ BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), f ≠ 0 ∧ ∀ s, f s ≠ 0 → Good (D.B (pb (φ 0) (ψ 0) s) (pb (φ 1) (ψ 1) s) (pb (φ 2) (ψ 2) s))
def AuxiliaryStatementTwentyThree : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.X → D.K1 → ∀ n : ℕ, ∃ t : Tor l (T0 l g), t ^ l ^ n ≠ 1 ∧ D.StableSubmoduleDichotomy t ∧ ∀ b c : ℕ, Good (D.B t (t ^ b) (t ^ c))
def FunctionalEquationSecondStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), (∀ t ≠ 1, ∃ m, m ∉ Submodule.span (Kb l) {ct t} ∧ ∀ γ ∈ D.FoxRepresentationKernel, D.a γ t *ᵥ m - m ∈ Submodule.span (Kb l) {ct t}) →
  ∀ t (γ : D.FoxRepresentationKernel), D.W t γ = 1
def FunctionalEquationFifthReduction : Prop := StableLineOverOriginProperty → AuxiliaryStatementTwenty → RootOfUnityValueProperty → AugmentationIdealRepresentationProperty → ReplicaNilpotenceCriterion → SemilinearMatrixActionProperty → CosetProjectionsInjectiveOrZero
def FunctionalEquationAuxOfStableLine : Prop := StableLineOverOriginProperty → InvariantQuotientProperty → AugmentationIdealRepresentationProperty → FunctionalEquationAuxiliary
def BdOf : Prop := LatticeBoundedFunctionFourthProperty → LatticeBoundedFunctionThirdProperty → FunctionalEquationAuxiliary → CosetProjectionsInjectiveOrZero → AuxiliaryStatementTwentyThree
def FunctionalEquationSecondStepReduction : Prop := StableLineOverOriginProperty → InvariantQuotientProperty → FunctionalEquationSecondStep

end PadicSections.G.Kal
