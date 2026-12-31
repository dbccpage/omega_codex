import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Centre
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Frames
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Conclusion
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem proPLaw_of [Forms.Rigidity.RiemannExistence] (tate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p)
    (mumfordTate : MumfordTateTateForms.CoreGen) (bound : Bound.PeriodBound)
    (fontaineMazur : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Motives.GlobalMembersAreParts p)
    (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Density.LocalDensity p) : ProPLaw :=
  Descent.proPLaw_of fun p _ odd =>
    have inputs (ι : ℂ ≃+* ℂ_[p]) : Count.Periods.Inputs ι :=
      { bound
        approximation := Bound.existsApproximation
        seed := Seeds.seed
        growth := Comparison.logarithmicGrowth p
        disc := Family.discExists_holds
        centre := Family.Varieties.centreExists ι
        frames := Family.Varieties.transportsAreFrames ι (Comparison.berthelotOgus p)
        fontaine := Comparison.fontaine tate p
        specialisations := Index.specialisationsExist
        monodromy := Index.monodromyExists ι }
    Count.membersAgree_of odd (fun ι => Count.localMapsAreGlobal odd (inputs ι) mumfordTate)
      Family.Varieties.tateFacts (Motives.curveMembersAreParts odd) (fontaineMazur p odd)
      Reduction.partsHaveGoodReduction (Density.localBigMonodromy density)

end MainClauses.AnabelianReciprocity.ProP
