import Gln.AnabelianGeometry.ProPReciprocityLaw.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Assembly

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem proPLawWithCusps_of [Forms.Rigidity.RiemannExistence] (tate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p)
    (mumfordTate : MumfordTateTateForms.CoreGen) (bound : Bound.PeriodBound)
    (fontaineMazur : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Motives.GlobalMembersAreParts p)
    (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Density.LocalDensity p) : ProPLawWithCusps := by
  intro p K _ _ X hp odd
  have := Fact.mk hp
  obtain ⟨ι⟩ : Nonempty (ℂ ≃+* ℂ_[p]) := Seeds.Place.nonempty_ringEquiv
  have inputs : Count.Periods.Inputs ι :=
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
  exact Cusps.isPuncturedCurve_of_isGeometric <| Cusps.markedMembersAgree_of odd
    (Count.Members.curveMembersAgree_of odd (Count.localMapsAreGlobal odd inputs mumfordTate) Family.Varieties.tateFacts
      (Motives.curveMembersAreParts odd) (fontaineMazur p odd) Reduction.partsHaveGoodReduction)
    (Density.localBigMonodromy density)

end MainClauses.AnabelianReciprocity.ProP
