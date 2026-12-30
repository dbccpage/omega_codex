import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FactorFibres
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Eigenspaces

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

variable {l : ℕ} [Fact l.Prime] {g : ℕ}
variable {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]

def AuxiliaryStatement₃ : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι Γ : Type) [Fintype ι] [DecidableEq ι] [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] (n : Fin 4 → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (a : Γ → ∀ i, Matrix (n i) (n i) (BoundedTorsionFunctionField l ι)), (∀ γ i, (a γ i).det ≠ 0) → GoodB a →
  ∃ f ∈ BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), f ≠ 0 ∧ ∀ s, f s ≠ 0 → ∀ a' : Γ → ∀ i, Matrix (n i) (n i) (Kb l), (∀ γ i, (a' γ i).det ≠ 0 ∧ ∀ p q, Red s (a γ i p q) (a' γ i p q)) → GoodB a'
def ActionOnEigenspaceAgrees : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.K1 → ∃ (r : D.FoxRepresentationKernel →₀ BoundedTorsionFunctionAlgebra l (T0 l g)) (f : BoundedTorsionFunctionAlgebra l (T0 l g)), f ≠ 0 ∧ (r.sum fun _ c => c) = 0 ∧
  ∀ t, ∀ m ∈ DotProductKernel t, (r.sum fun γ c => c.1 t • D.a γ t *ᵥ m) - f.1 t • m ∈ Submodule.span (Kb l) {ct t}
def Bad (D : FoxMatrixLiftData l g G G₀) (s : Tor l (Fin 3 → T0 l g)) : Prop :=
  ¬ Good (D.B (pb (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) 0) 1 s) (pb (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) 1) 1 s) (pb (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) 2) 1 s))
def SliceProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), ∀ γ t b c, Good (D.B (tw (D.ρ γ) t) (tw (D.ρ γ) b) (tw (D.ρ γ) c)) ↔ Good (D.B t b c)
def CosetWithFinitelyManyImages : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), ∀ c : Submodule ℤ_[l] (Fin 3 → T0 l g) × Tor l (Fin 3 → T0 l g), (∀ a, (l : ℤ_[l]) • a ∈ c.1 → a ∈ c.1) → ∀ H₀ : Subgroup G, IsOpen (H₀ : Set G) →
  (Set.range fun γ : H₀ => c.1.comap (LinearMap.compLeft (Matrix.mulVecLin (D.ρ γ)) (Fin 3))).Finite → ∃ (b : ℕ) (e : ((Fin 3 → T0 l g) ⧸ c.1) ≃ₗ[ℤ_[l]] (Fin b → ℤ_[l])) (H : Subgroup G) (r : _),
    ∀ i, IsStableCosetProjection D H r ((e.toLinearMap.comp c.1.mkQ).toAddMonoidHom.comp (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) i)) (pb (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) i) 1 c.2)
def FourVectorSlice : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.X → D.K1 → ∀ o : Fin 3 → Option (Tor l (T0 l g)), ∃ Y : Finset (T0 l g × Kb l), (∀ p ∈ Y, p.1 ≠ 0) ∧ ∀ t b c, ¬ Good (D.B t b c) →
  (∀ i ψ, o i = some ψ → ![b, c, b * c] i = ψ) → ∃ p ∈ Y, t.1 p.1 = p.2 ∨ ∃ i, o i = none ∧ (![b, c, b * c] i).1 p.1 = p.2
def SliceCosetProjectionReduction : Prop := FactorFibresProperty → FactorFibreProperty → BaseLevelStatement → RootOfUnityValueProperty → NormalSubgroupLinearSystemProperty → AuxiliaryStatement₃ → CosetProjectionsInjectiveOrZero
def ActionOnEigenspaceReduction : Prop := FactorFibresProperty → FactorFibreProperty → AugmentationIdealRepresentationProperty → ActionOnEigenspaceAgrees
def FunctionalEquationAuxOfEigenspace : Prop := ActionOnEigenspaceAgrees → InvariantQuotientProperty → FunctionalEquationAuxiliary
def FourVectorSliceReduction : Prop := LatticeBoundedFunctionFourthProperty → SliceProperty → CosetWithFinitelyManyImages → CosetProjectionsInjectiveOrZero → FourVectorSlice

end PadicSections.G.Kal
