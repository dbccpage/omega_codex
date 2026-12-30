import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Defs

namespace PadicSections
namespace G

def FiniteModuleLimit.Good {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) : Prop :=
  (∀ a (h : a ≤ a) (x : L.X a), L.t a a h x = x) ∧
  (∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (x : L.X c),
    L.t a b hab (L.t b c hbc x) = L.t a c (hab.trans hbc) x)

def InverseLimitCuspPrincipal : Prop :=
  ∀ (ι D A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (c : ι → D) (L : FiniteModuleLimit D A),
    L.Good → CuspPrincipalAtLevels c L → ParabolicCrossedHomPrincipal c A

def InverseLimitAugmentationValues : Prop :=
  ∀ (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (de : P) (cp : ι → P) (L : FiniteModuleLimit D A),
    L.Good → Continuous π → IsTopologicallyFG₂ P → ValuesInAugmentationAtLevels π de cp L → AugmentationAttainedAtLevels π de cp L →
      ParabolicCrossedHomValuesAugmentation π de cp A

def InverseLimitCuspRealization : Prop :=
  ∀ (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (cp : ι → P) (L : FiniteModuleLimit D A),
    L.Good → Continuous π → IsTopologicallyFG₂ P → CuspRealizationAtLevels π cp L → CuspRestrictionH1Surjective π cp A

end G
end PadicSections
