import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace MultiplicityOne₂

open Matrix

variable (l : ℕ) [Fact l.Prime]

structure CongruenceRepresentation {E : Type} [Group E] [TopologicalSpace E] (H : Subgroup E) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  ρ : E →* Matrix ι ι ℤ_[l]
  a : Matrix ι ι ℤ_[l]
  cont : Continuous ρ
  one : ∀ h ∈ H, ∃ M, ρ h = 1 + (l : ℤ_[l]) ^ 2 • M
  comm : ∀ e, a * ρ e = ρ e * a

attribute [instance] CongruenceRepresentation.fin CongruenceRepresentation.dec

def TT {E : Type} [Group E] [TopologicalSpace E] (H : Subgroup E) : Set (E → ℤ_[l]) :=
  {f | ∃ R : CongruenceRepresentation l H, ∀ e, f e = trace (R.a * R.ρ e)}

variable {l}

def ContinuousCocycles₃ {F ι : Type} [Group F] [TopologicalSpace F] [Fintype ι] [DecidableEq ι] (ρ : F →* Matrix ι ι ℤ_[l]) :
    Submodule ℤ_[l] (F → ι → ℤ_[l]) where
  carrier := {z | Continuous z ∧ ∀ g h, z (g * h) = z g + ρ g *ᵥ z h}
  add_mem' := by
    rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    refine ⟨hz.add hw, fun g h => ?_⟩
    simp only [Pi.add_apply, hz', hw', Matrix.mulVec_add]
    abel
  zero_mem' := ⟨continuous_const, fun g h => by simp⟩
  smul_mem' := by
    rintro a z ⟨hz, hz'⟩
    refine ⟨hz.const_smul a, fun g h => ?_⟩
    simp only [Pi.smul_apply, hz', smul_add, Matrix.mulVec_smul]

def IsEulerTrace {F ι : Type} [Group F] [TopologicalSpace F] [Fintype ι] [DecidableEq ι] (ρ : F →* Matrix ι ι ℤ_[l])
    (α : MulAut F) (Φ : Matrix ι ι ℤ_[l]) (c : ℤ_[l]) : Prop :=
  ∃ T : ContinuousCocycles₃ ρ →ₗ[ℤ_[l]] ContinuousCocycles₃ ρ, (∀ z f, (T z).1 (α f) = Φ *ᵥ z.1 f) ∧ c = trace Φ - LinearMap.trace ℤ_[l] _ T

def IsTopologicallyFG₃ (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∃ s : Finset F, Dense ((Subgroup.closure (s : Set F) : Subgroup F) : Set F)

def PadicFunctionSubalgebraStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Group E] [TopologicalSpace E] (H : Subgroup E),
    (∃ A : Subalgebra ℤ_[l] (E → ℤ_[l]), (A : Set _) = TT l H) ∧ ∀ f ∈ TT l H, Continuous f ∧
    (∀ t : ℕ, (fun e => f (e ^ t)) ∈ TT l H) ∧
    ∀ (E' : Type) [Group E'] [TopologicalSpace E'] (φ : E' →* E), Continuous φ → ∀ H' : Subgroup E',
      H' ≤ H.comap φ → (fun e => f (φ e)) ∈ TT l H'

def UniformSubgroupForRepresentations : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E' E : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (pr : E' →* E), Continuous pr →
    Function.Surjective pr → IsTopologicallyFG₃ pr.ker → ∀ H' : Subgroup E', H'.Normal → IsOpen (H' : Set E') →
    ∃ H : Subgroup E, H.Normal ∧ IsOpen (H : Set E) ∧ ∀ R : CongruenceRepresentation l H', ∃ f ∈ TT l H, ∀ e,
      IsEulerTrace (R.ρ.comp pr.ker.subtype) (MulAut.conjNormal e) (R.a * R.ρ e) (f (pr e))

def SymmetrisedMonomialFibreSum : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E' E : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [Group E] [TopologicalSpace E] [T2Space E] (pr : E' →* E) [Fintype pr.ker], Continuous pr →
    Function.Surjective pr → ∀ H' : Subgroup E', ∀ f₀ ∈ TT l H',
  ∀ (d : ℕ) (s : Fin d → ℕ) (J : Type) [Fintype J] (Φ : J → Fin d → E'),
    (∀ y : E', ∃ σ : Equiv.Perm J, ∀ j i, Φ (σ j) i = y * Φ j i * y⁻¹) → (∀ i, 1 ≤ s i) →
    ∃ f ∈ TT l (H'.map pr), ∀ e, f (pr e) = ∑ g : pr.ker, ∑ j, ∏ i, f₀ (Φ j i * ((g : E') * e) ^ s i)

def CompactGroupSpanStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G), ∀ f ∈ TT l H, ∀ U : Set G, IsOpen U → (∃ g ∈ U, g ∈ H) → (∀ g ∈ U, g ∈ H → f g = 0) →
    ∀ g ∈ H, f g = 0

def CharacterIndependence₂ : Prop :=
  ∀ (A K : Type) [Monoid A] [CommRing K] [IsDomain K] [CharZero K] (I J : Type) [Fintype I] [Fintype J]
    (φ : I → A →* K) (ψ : J → A →* K), (∀ a, ∑ i, φ i a = ∑ j, ψ j a) → ∀ i, ∃ j, φ i = ψ j

def LimitOfMatches : Prop :=
  ∀ (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (F F' : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'],
    (∀ m, IsOpen (FrattiniFrame.frattiniSeries₂ F l m : Set F)) → (⨅ m, FrattiniFrame.frattiniSeries₂ F l m) = ⊥ →
  ∀ (I : Type) (g : I → G) (be : I → F ≃ₜ* F'), DenseRange g → ∀ (n : ℕ) (Z : Fin n → Subgroup F)
    (Z' : Fin n → Subgroup F'), (∀ i, IsClosed (Z i : Set F) ∧ IsClosed (Z' i : Set F')) →
    (∀ u i, ∃ d : F', ∀ x, x ∈ Z i ↔ d * be u x * d⁻¹ ∈ Z' i) →
  ∃ ga : F ≃ₜ* F', (∀ i, ∃ d : F', ∀ x, x ∈ Z i ↔ d * ga x * d⁻¹ ∈ Z' i) ∧
    ∀ (m : ℕ) (H : Subgroup G), IsOpen (H : Set G) → ∃ U : Set G, IsOpen U ∧ (∃ h ∈ U, h ∈ H) ∧
      U ⊆ closure (g '' {u | ∀ x, (ga x)⁻¹ * be u x ∈ FrattiniFrame.frattiniSeries₂ F' l m})

end MultiplicityOne₂
end G
end PadicSections
