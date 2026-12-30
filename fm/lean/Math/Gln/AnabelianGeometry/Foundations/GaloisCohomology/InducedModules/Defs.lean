import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Defs

namespace PadicSections
namespace G

def InducedCosetFunctions (G : Type) [Group G] (N : Subgroup G) (B : Type) : Type := G ⧸ N → B

namespace InducedCosetFunctions
variable {G : Type} [Group G] {N : Subgroup G} {B : Type} [AddCommGroup B]

instance instAddCommGroup : AddCommGroup (InducedCosetFunctions G N B) := Pi.addCommGroup

instance instTopologicalSpace : TopologicalSpace (InducedCosetFunctions G N B) := ⊥

instance instDiscreteTopology : DiscreteTopology (InducedCosetFunctions G N B) := ⟨rfl⟩

instance instDistribMulAction : DistribMulAction G (InducedCosetFunctions G N B) where
  smul g φ := fun y => φ (g⁻¹ • y)
  one_smul φ := by funext y; show φ ((1 : G)⁻¹ • y) = φ y; simp
  mul_smul g h φ := by funext y; show φ ((g * h)⁻¹ • y) = φ (h⁻¹ • g⁻¹ • y); rw [mul_inv_rev, mul_smul]
  smul_zero g := rfl
  smul_add g φ ψ := rfl

theorem smul_apply (g : G) (φ : InducedCosetFunctions G N B) (y : G ⧸ N) : (g • φ) y = φ (g⁻¹ • y) := rfl

end InducedCosetFunctions

open Classical in
noncomputable def inducedFiberSum {G : Type} [Group G] {N'' N : Subgroup G} (_h : N'' ≤ N) {B : Type}
    [AddCommGroup B] (φ : InducedCosetFunctions G N'' B) : InducedCosetFunctions G N B :=
  fun y => ∑ᶠ z : G ⧸ N'', if (QuotientGroup.mk (Quotient.out z) : G ⧸ N) = y then φ z else 0

def shapiroMap {G : Type} [Group G] (N : Subgroup G) {B : Type} [AddCommGroup B]
    (f : G → InducedCosetFunctions G N B) (g : G) : B :=
  f g (QuotientGroup.mk 1)

def ShapiroInjective : Prop :=
  ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (B : Type) [AddCommGroup B]
    (f : G → InducedCosetFunctions G N B),
    IsCrossedHomThrough (MonoidHom.id G) f → (IsPrincipalCrossedHom (MonoidHom.id G) f ↔ ∀ h ∈ N, shapiroMap N f h = 0)

def ShapiroSurjective : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (χ : N →* Multiplicative B),
    ∃ f : G → InducedCosetFunctions G N B, IsCrossedHomThrough (MonoidHom.id G) f ∧
      (∀ h : N, shapiroMap N f h = Multiplicative.toAdd (χ h)) ∧
      (IsOpen (N : Set G) → Continuous (fun h : N => Multiplicative.toAdd (χ h)) → Continuous f)

def ShapiroPrincipalAtIff : Prop :=
  ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] [N.FiniteIndex] (B : Type) [AddCommGroup B]
    (f : G → InducedCosetFunctions G N B), IsCrossedHomThrough (MonoidHom.id G) f → ∀ x : G,
    (IsPrincipalCrossedHomAt (MonoidHom.id G) f x ↔
      ∀ (w : G) (k : ℤ), w * x ^ k * w⁻¹ ∈ N → shapiroMap N f (w * x ^ k * w⁻¹) = 0)

def ShapiroFiberSumTransfer : Prop :=
  ∀ (G : Type) [Group G] (N'' N : Subgroup G) [N''.Normal] [N.Normal] (hN : N'' ≤ N)
    [(N''.subgroupOf N).FiniteIndex] (B : Type) [AddCommGroup B] (f : G → InducedCosetFunctions G N'' B),
    IsCrossedHomThrough (MonoidHom.id G) f → ∀ χ : N''.subgroupOf N →* Multiplicative B,
    (∀ k : N''.subgroupOf N, shapiroMap N'' f ((k : N) : G) = Multiplicative.toAdd (χ k)) →
    ∀ h : N, shapiroMap N (fun g => inducedFiberSum hN (f g)) (h : G) =
      Multiplicative.toAdd (MonoidHom.transfer χ h)

end G
end PadicSections
