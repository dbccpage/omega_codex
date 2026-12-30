import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Members
open AnabelianReciprocityLaw

def CurveMembersAgree (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (K : Type) [Field K] [NumberField K] (X : Extension K)
    (m : Marking X P) (ι : AlgebraicClosure K →+* PadicAlgCl p) (Y : Curve p (PadicAlgCl p) P)
    (Ψ : (PadicAlgCl p ≃+* PadicAlgCl p) → MulAut P), 2 ≤ g → IsProSurfaceGroup p g P →
    Motives.IsGeometricMarking p m → m.Induces ι (localGalois p) Y.aut →
    m.Induces ι (globalGalois _) Ψ → Density.HasBigMonodromy Y →
    ∀ᶠ t in generic p P, AgreeProjectively t (globalGalois _) Y.aut Ψ

end MainClauses.AnabelianReciprocity.ProP.Count.Members
