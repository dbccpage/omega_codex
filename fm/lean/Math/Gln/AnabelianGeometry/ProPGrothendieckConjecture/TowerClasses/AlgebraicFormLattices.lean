import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.GaloisAction

namespace ProPGrothendieck.C.ClosedSurfaceGroupGalois.WithoutMarkedPairing.AlgebraicFormLattices
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights
open AbsoluteGrothendieck.L0 (chi form)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} (z : Pt M)

def Alg (A : Arith X.toBase) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
    A.ρ1 u v ∈ M.V ∧ ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

end
end ProPGrothendieck.C.ClosedSurfaceGroupGalois.WithoutMarkedPairing.AlgebraicFormLattices
