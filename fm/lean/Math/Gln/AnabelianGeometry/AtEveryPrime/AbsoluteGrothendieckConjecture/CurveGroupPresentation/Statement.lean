import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement

namespace AbsoluteGrothendieck.CurveGroupType
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll ListsCuspDoubleCosets IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)

noncomputable section

section
variable (p : ℕ) [Fact p.Prime]

def PadicInstanceOfLocalHypothesesAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (n : ℕ) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (a : Γ →* RingAut M),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Lists b S → Mod p b a → 1 ≤ n → 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + n →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → π.ker) (x : Fin n → π.ker)
      (ρ : GaM M →* π.ker) (ε : ℕ+ → Qb p) (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)),
      Continuous π ∧ Function.Surjective π ∧ IsUnramifiedOutsideGroup S ρ ∧
      IsQuotW p π.ker.subtype π x (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) M b S ρ a ε Φ ∧ Hyp p π α β x

def ExistsMarkedExtensionInstanceAtEveryPrime : Prop := 2 ≤ p → ∀ g n : ℕ, 1 ≤ n → 3 ≤ 2 * g + n →
    ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (x : Fin n → π.ker),
      IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ Hyp p π α β x

end

end

end AbsoluteGrothendieck.CurveGroupType
