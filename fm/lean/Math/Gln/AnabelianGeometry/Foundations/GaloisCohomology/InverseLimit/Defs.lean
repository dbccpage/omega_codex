import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Defs

namespace PadicSections
namespace G

structure FiniteModuleLimit (D : Type) [Group D] [TopologicalSpace D] (A : Type) [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] where
  I : Type
  [pre : Preorder I]
  [dir : IsDirected I (· ≤ ·)]
  [ne : Nonempty I]
  X : I → Type
  [grp : ∀ a, AddCommGroup (X a)]
  [fin : ∀ a, Finite (X a)]
  [act : ∀ a, DistribMulAction D (X a)]
  stab_open : ∀ a (x : X a), IsOpen {g : D | g • x = x}
  p : ∀ a, A →+ X a
  p_smul : ∀ a (g : D) (m : A), p a (g • m) = g • p a m
  t : ∀ a b, a ≤ b → X b →+ X a
  t_smul : ∀ a b (h : a ≤ b) (g : D) (x : X b), t a b h (g • x) = g • t a b h x
  t_surj : ∀ a b (h : a ≤ b), Function.Surjective (t a b h)
  t_p : ∀ a b (h : a ≤ b) (m : A), t a b h (p b m) = p a m
  sep : ∀ m : A, (∀ a, p a m = 0) → m = 0
  lim : ∀ x : (∀ a, X a), (∀ a b (h : a ≤ b), t a b h (x b) = x a) → ∃ m : A, ∀ a, p a m = x a
  top : IsTopologicalAddGroup A
  nhds0 : (nhds (0 : A)).HasBasis (fun _ : I => True) (fun a => {m : A | p a m = 0})

attribute [instance] FiniteModuleLimit.pre FiniteModuleLimit.dir FiniteModuleLimit.ne FiniteModuleLimit.grp FiniteModuleLimit.fin FiniteModuleLimit.act

namespace FiniteModuleLimit

instance topX {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (a : L.I) :
    TopologicalSpace (L.X a) := ⊥

end FiniteModuleLimit

section
variable {ι D P A : Type} [Group D] [TopologicalSpace D] [Group P] [TopologicalSpace P]
  [AddCommGroup A] [DistribMulAction D A] [TopologicalSpace A]

def CuspPrincipalAtLevels (c : ι → D) (L : FiniteModuleLimit D A) : Prop :=
  ∀ a, ∃ b, ∃ h : a ≤ b, ∀ f : D → L.X b, Continuous f → IsCrossedHomThrough (MonoidHom.id D) f →
    (∀ i, IsPrincipalCrossedHomAt (MonoidHom.id D) f (c i)) → IsPrincipalCrossedHom (MonoidHom.id D) (fun g => L.t a b h (f g))

def ValuesInAugmentationAtLevels (π : P →* D) (de : P) (cp : ι → P) (L : FiniteModuleLimit D A) : Prop :=
  ∀ a, ∃ b, ∃ h : a ≤ b, ∀ f : P → L.X b, Continuous f → IsCrossedHomThrough π f →
    (∀ i, IsPrincipalCrossedHomAt π f (cp i)) →
      L.t a b h (f de) ∈ AddSubgroup.closure {x : L.X a | ∃ g : D, ∃ m, x = g • m - m}

def AugmentationAttainedAtLevels (π : P →* D) (de : P) (cp : ι → P) (L : FiniteModuleLimit D A) : Prop :=
  ∀ a, ∃ b, ∃ h : a ≤ b, ∀ x ∈ AddSubgroup.closure {x : L.X b | ∃ g : D, ∃ m, x = g • m - m},
    ∃ f : P → L.X a, Continuous f ∧ IsCrossedHomThrough π f ∧ (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧
      f de = L.t a b h x

def CuspRealizationAtLevels (π : P →* D) (cp : ι → P) (L : FiniteModuleLimit D A) : Prop :=
  ∀ a, ∃ b, ∃ h : a ≤ b, ∀ y : ι → L.X b, ∃ f : P → L.X a, Continuous f ∧ IsCrossedHomThrough π f ∧
    ∀ i, ∃ m, f (cp i) - L.t a b h (y i) = π (cp i) • m - m

def IsTopologicallyFG₂ (P : Type) [Group P] [TopologicalSpace P] : Prop :=
  ∃ s : Set P, s.Finite ∧ closure (Subgroup.closure s : Set P) = Set.univ

end

def LimitCuspPrincipal : Prop :=
  ∀ (ι D A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (c : ι → D) (L : FiniteModuleLimit D A),
    IsTopologicallyFG₂ D → CuspPrincipalAtLevels c L → ParabolicCrossedHomPrincipal c A

def LimitAugmentationValues : Prop :=
  ∀ (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (de : P) (cp : ι → P) (L : FiniteModuleLimit D A),
    Continuous π → IsTopologicallyFG₂ P → ValuesInAugmentationAtLevels π de cp L → AugmentationAttainedAtLevels π de cp L → ParabolicCrossedHomValuesAugmentation π de cp A

def LimitCuspRealization : Prop :=
  ∀ (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (cp : ι → P) (L : FiniteModuleLimit D A),
    Continuous π → IsTopologicallyFG₂ P → CuspRealizationAtLevels π cp L → CuspRestrictionH1Surjective π cp A

end G
end PadicSections
