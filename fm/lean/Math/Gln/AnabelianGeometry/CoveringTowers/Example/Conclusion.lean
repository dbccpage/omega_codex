import Gln.AnabelianGeometry.CoveringTowers.Example.Assembly
import Gln.AnabelianGeometry.CoveringTowers.Example.Burau
import Gln.AnabelianGeometry.CoveringTowers.Example.Curves
import Gln.AnabelianGeometry.CoveringTowers.Example.FullImage
import Gln.AnabelianGeometry.CoveringTowers.Example.Hilbert
import Gln.AnabelianGeometry.CoveringTowers.Example.Hyperelliptic
import Gln.AnabelianGeometry.CoveringTowers.Example.Monodromy
import Gln.AnabelianGeometry.CoveringTowers.Example.Multiplier
import Gln.AnabelianGeometry.CoveringTowers.Forms.Conclusion
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.WeilPairingDuality
import Gln.Motives.AbelianVarieties.HilbertIrreducibility.OneParameter

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Example

theorem fullCurveTheorem : FullCurveTheorem :=
  fullCurveTheorem_of
    (monodromyStep_of (hilbertStep_of fun _ h K _ =>
      ShtukaTheory.Abelian.Reference.Approx.OneParameter.exists_no_root h K))
    (hyperellipticStep_of fun _ _ _ C => let ⟨Y, M, h, _⟩ := C.exists_extension_model; ⟨Y, M, h⟩)
    picardLefschetzStep fullImageStep isCurve_and_hasType

theorem multiplierTheorem : MultiplierTheorem :=
  multiplierTheorem_of AnabelianReciprocityLaw.Complements.weilPairingExists

theorem towerExistenceTheorem : TowerExistenceTheorem :=
  towerExistenceTheorem_of fullCurveTheorem multiplierTheorem curveTheorem

end MainClauses.AnabelianReciprocity.Tower
