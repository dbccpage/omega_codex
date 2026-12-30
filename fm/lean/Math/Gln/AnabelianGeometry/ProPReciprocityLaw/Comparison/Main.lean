import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Conjugates.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Comparison

theorem logarithmicGrowth (p : ℕ) [Fact p.Prime] : Seeds.LogarithmicGrowth p :=
  Seeds.logarithmicGrowth_of (modelExists p) (taylorClasses p)

theorem berthelotOgus (p : ℕ) [Fact p.Prime] : BerthelotOgus p :=
  berthelotOgus_of p (modelExists p) (formalMapExists p) (horizontal p) (Seeds.integralsIndependent p)

theorem fontaine (tate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p) (p : ℕ) [Fact p.Prime] :
    Fontaine p :=
  fontaine_of p (periodRingExists tate) periodMapExists (modelExists p) (formalMapExists p)
    (horizontal p)

end MainClauses.AnabelianReciprocity.ProP.Comparison
