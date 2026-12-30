import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms
open AnabelianReciprocityLaw

variable (p : ℕ) [Fact p.Prime]

def WeilMembersAreParts : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : Automorphism p → MulAut X.Δ) (V : OpenNormalSubgroup X.Δ) (t : Character p V.toSubgroup)
    (j : PadicAlgCl p →+* ℂ), IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ →
    IsOpen (t.ker : Set V.toSubgroup) → 0 < Module.finrank (PadicAlgCl p) (Member t) →
    ActsIrreducibly t (globalGalois _) (restrictAut V.toSubgroup ∘ Ψ) →
    Nonempty (Motives.Part j ∅ fun σ => memberAction t (restrictAut V.toSubgroup (Ψ σ)))

def CurveOfLocalCurve : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Y : Curve p (PadicAlgCl p) X.Δ), IsWeil p g X → (Marking.id X).Induces ι (localGalois p) Y.aut → IsCurve p X

end MainClauses.AnabelianReciprocity.ProP.Eigenforms
