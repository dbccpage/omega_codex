import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.AbelianWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open ProPGrothendieck

theorem localOfCurves : LocalOfCurves :=
  localOfCurves_of MotivicMarkedExtensions.ProPCurves.L.KC_holds MonodromyTensorLemmas.monodromy_lemma3.2.2.2.2.1 MonodromyTensorLemmas.E.B.layerRootLemma1_holds MonodromyTensorLemmas.E.B.z_ep
    (MonodromyTensorLemmas.E.B.monodromy_lemma_of_complex_embedding (fun p _ => (MarkedExtensions₂.M.nonempty_Qb_ringEquiv_complex p).map (·.toRingHom)) (MotivicMarkedExtensions.X.xa_of MeasureValuedCocycles.places_lemma_one_holds))
    AbsoluteGrothendieck.CharacterOnH2FromWeights.profiniteInertiaChiOnH2Iff_holds

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
