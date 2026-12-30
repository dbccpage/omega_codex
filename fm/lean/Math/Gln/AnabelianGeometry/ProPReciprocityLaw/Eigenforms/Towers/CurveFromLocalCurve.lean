import Gln.AnabelianGeometry.ProPReciprocityLaw.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.OnePlace

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms

theorem curveOfLocalCurve_of_periodBound [Forms.Rigidity.RiemannExistence]
    (tate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p) (mumfordTate : MumfordTateTateForms.CoreGen) (bound : Bound.PeriodBound)
    (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Density.LocalDensity p) {p : ℕ} [Fact p.Prime] (odd : p ≠ 2)
    (parts : WeilMembersAreParts p) : CurveOfLocalCurve p :=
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
  curveOfLocalCurve_of_localBigMonodromy (fun ι => Count.localMapsAreGlobal odd (inputs ι) mumfordTate) Family.Varieties.tateFacts
    (Motives.curveMembersAreParts odd) parts Reduction.partsHaveGoodReduction (Density.localBigMonodromy density)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms
