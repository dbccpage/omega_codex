import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Harnack.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Superharmonic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Rigidity
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Discriminant.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Constants
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Varieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Index

theorem discriminantBound : DiscriminantBound :=
  discriminantBound_of thickPartConnected harnackInequality hodgeFormLaws gramSuperharmonic

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

theorem monodromyIsLarge : MonodromyIsLarge ι :=
  monodromyIsLarge_of ι discriminantBound (rigidity_of harnackInequality) variationExists liftsExist
    varietiesSpecialise

theorem monodromyExists : MonodromyExists ι :=
  monodromyExists_of (constantFieldIsSmall ι) (monodromyIsLarge ι)

end MainClauses.AnabelianReciprocity.ProP.Index
