import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.SeparatingChart
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LocalMapsAreGlobalAtTwo
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.TwistedHomologyOfLevels
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.BigMonodromyAtTwo
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.HeckeTranslatesByRotations
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Motives

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two
open AnabelianReciprocityLaw.DeRham (AxSenTate)

open SmallDisc in
theorem smallDiscFacts {ι : ℂ ≃+* ℂ_[2]} (tate : AxSenTate 2) (bound : OneDiscBound ι) : Count.SmallDiscFacts ι where
  bound := bound
  chart := separatingChartExists ι
  transports := transportsExist_holds ι
  regular := transportsAreRegular_holds ι
  transcendental := transcendentalPointsExist_holds ι
  frames := framesExist
  homs := homsAreAlgebraic
  rotations := Hecke.heckeTranslatesByRotationsExist₂ (transportsExist_holds ι) (transportsAreRegular_holds ι) (transportsAreNear_holds ι)
    (jetsConverge_holds ι) (transportsAreDetermined_holds ι) (Model.oddPointsAreApart_holds ι)
    (Comparison.compositesAreCrystalline ι) (by norm_num)
  laws := Comparison.crystallineLaws ι
  unique := Comparison.crystallineIsUnique ι tate
  compares := Comparison.crystallineCompares ι tate

structure Inputs : Prop where
  tate : AxSenTate 2
  mumfordTate : MumfordTateTateForms.CoreGen
  hilbert : Count.Hilbert.HilbertIrreducibility
  bound : ∀ ι, SmallDisc.OneDiscBound ι
  fontaineMazur : ProP.Motives.GlobalMembersAreParts 2

namespace Inputs
variable (H : Inputs)
include H

theorem curveMembersAgree : Count.CurveMembersAgreeAtTwo :=
  Seeds.Place.nonempty_ringEquiv.elim fun ι => Count.curveMembersAgreeAtTwo_of
    (Count.localMapsAreGlobalAtTwo H.hilbert H.mumfordTate (smallDiscFacts H.tate (H.bound ι)))
    (Tate.curveMembersAreParts 2) H.fontaineMazur

variable [Forms.Rigidity.RiemannExistence]

theorem levelsHaveBigMonodromy : Count.LevelsHaveBigMonodromy :=
  fun _ _ _ _ _ _ _ _ => eventually_hasBigMonodromy H.tate

theorem membersAgree : Descent.MembersAgree 2 :=
  Count.membersAgree_two_of H.curveMembersAgree H.levelsHaveBigMonodromy

theorem proPLawAtEveryPrime (odd : ProPLaw) : ProPLawAtEveryPrime := by
  intro p g K _ _ X prime hg hΔ geometric
  obtain rfl | ne := eq_or_ne p 2
  · exact Descent.isCurve_of_isGeometric H.membersAgree hg hΔ geometric
  · exact odd p g K X prime ne hg hΔ geometric

end Inputs

end MainClauses.AnabelianReciprocity.ProP.Two
