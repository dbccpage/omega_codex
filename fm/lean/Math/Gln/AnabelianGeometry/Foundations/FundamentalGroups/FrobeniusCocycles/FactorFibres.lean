import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.FunctionalEquation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LinearSystemPart02

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

variable {l : ℕ} [Fact l.Prime] {g : ℕ}
variable {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev BoundedTorsionFunctionField (l : ℕ) [Fact l.Prime] (ι : Type) : Type := FractionRing (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))
abbrev I0 {g : ℕ} (i₀ : Fin g) : Type := {j : J g // j.1 ≠ i₀}
def cJ {k : Type} [Field k] {g : ℕ} (d : J g → k) (i : J g) : k := if i.2 then -d (i.1, false) else d (i.1, true)
def up {k : Type} [Field k] {g : ℕ} (i₀ : Fin g) (d : J g → k) : Matrix (J g) (I0 i₀) k := fun i j => if i = (i₀, false) then -d j.1 / d i else if i = j.1 then 1 else 0
def dn {k : Type} [Field k] {g : ℕ} (i₀ : Fin g) (d : J g → k) : Matrix (I0 i₀) (J g) k := fun j i => if i = (i₀, true) then -cJ d j.1 / cJ d i else if i = j.1 then 1 else 0
def DownMulUpEqOne : Prop := ∀ (k : Type) [Field k] (g : ℕ) (i₀ : Fin g) (d : J g → k), d (i₀, false) ≠ 0 → dn i₀ d * up i₀ d = 1 ∧ d ᵥ* up i₀ d = 0 ∧ dn i₀ d *ᵥ cJ d = 0 ∧
  (∀ m, d ⬝ᵥ m = 0 → ∃ x : k, up i₀ d *ᵥ (dn i₀ d *ᵥ m) = m + x • cJ d) ∧ ∀ a v, a *ᵥ cJ d = v • cJ d → d ᵥ* a = d → a.det = v * (dn i₀ d * a * up i₀ d).det
def Red (s : Tor l (ι → ℤ_[l])) (x : (BoundedTorsionFunctionField l ι)) (y : Kb l) : Prop := ∃ a b : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), b.1 s ≠ 0 ∧ x * algebraMap _ _ b = algebraMap _ _ a ∧ y * b.1 s = a.1 s
def Tau {H : Type} [Group H] (r : H →* Matrix ι ι ℤ_[l]) (τ : H →* RingAut (BoundedTorsionFunctionField l ι)) : Prop :=
  ∀ γ (a a' : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])), (∀ s, a'.1 s = a.1 (tw (r γ) s)) → τ γ (algebraMap _ _ a) = algebraMap _ _ a'
def FactorFibresProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → ∃ τ, Tau r τ ∧ ∀ x : (BoundedTorsionFunctionField l ι), (∀ γ, τ γ x = x) ↔ x ∈ Set.range (algebraMap (Kb l) (BoundedTorsionFunctionField l ι))
def Fac (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (τ : H →* RingAut (BoundedTorsionFunctionField l ι)) (φ : T0 l g →+ (ι → ℤ_[l])) (ψ : Tor l (T0 l g)) {n : Type} [Fintype n] [DecidableEq n] (A : H → Matrix n n (BoundedTorsionFunctionField l ι)) : Prop :=
  A 1 = 1 ∧ (∀ γ δ, A (γ * δ) = A γ * (A δ).map (τ γ)) ∧ ∃ f ∈ BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), f ≠ 0 ∧ ∀ s, f s ≠ 0 → ∃ e : DotProductKernelQuotient (pb φ ψ s) ≃ₗ[Kb l] (n → Kb l),
    ∀ (γ : H) (h : (γ : G) ∈ D.FoxRepresentationKernel) i j, Red s (A γ i j) (e (D.W _ ⟨γ, h⟩ (e.symm (Pi.single j 1))) i)
def FactorFibreProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → Function.Injective φ → ∀ τ, Tau r τ → ∀ i₀ : Fin g, ∃ A : H → Matrix (I0 i₀) (I0 i₀) (BoundedTorsionFunctionField l ι), Fac D H τ φ ψ A ∧
  (∀ N : Submodule (BoundedTorsionFunctionField l ι) (I0 i₀ → (BoundedTorsionFunctionField l ι)), (∀ γ, ∀ m ∈ N, A γ *ᵥ (τ γ ∘ m) ∈ N) → N = ⊥ ∨ N = ⊤) ∧
  ∀ γ : H, (γ : G) ∈ D.FoxRepresentationKernel → ∀ b : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), (A γ).det = algebraMap _ _ b ↔ ∀ s, (D.a γ (pb φ ψ s)).det = D.v γ (pb φ ψ s) * b.1 s
def BaseLevelStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → φ = 0 → ∀ τ, Tau r τ → ∃ (n : ℕ) (A : H → Matrix (Fin n) (Fin n) (Kb l)), Fac D H τ φ ψ fun γ => (A γ).map (algebraMap _ _)

end PadicSections.G.Kal
