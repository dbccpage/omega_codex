import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.FiniteExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.AtAlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.SylowRestrictScalars
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.CompatibleSystemMain
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.Main
import Gln.AnabelianGeometry.Foundations.Valuations.SamePlace.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.Main
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantResidue.Main

noncomputable section

namespace PadicSections
namespace G

open HE IntermediateField

theorem tameInertiaGenerator_of_finiteDimensional (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hK : B.IsFunField ka K) (hp : p.Prime) (_hl : l.Prime) (_hpl : p ≠ l)
    (F : IntermediateField K (Cl K)) (hFd : FiniteDimensional K F) (r : ℕ) [Fact r.Prime]
    (hrp : r ≠ p) : TameGeneratorAndFrattiniForm p F (Cl K) r := by
  have hfin : Finite (algebraicClosure ka F) := finite_algebraicClosure_of_isFunField (k := ka) (L := K) hK
  have hch : CharP (algebraicClosure ka F) p :=
    (Algebra.charP_iff ka (algebraicClosure ka F) p).1 inferInstance
  have hcl : IsAlgClosure F (Cl K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  exact tame_generator_and_frattini_decomposition p (algebraicClosure ka F) F (Cl K)
    ⟨hp, hfin, hch, isFunField_algebraicClosure_of_finiteDimensional₂ (k := ka) (L := K) hK, hcl⟩ r hrp

theorem partnerPlaceProperties_of_inertiaTransfer (hB4 : InertiaTransferFiniteExt) : BlockH :=
  blockH_of_leaves_n4
    (fun p _ r _ hrp => powerConjugateInInertia_of_isFunField p (ZMod p) (RatFunc (ZMod p)) Fact.out inferInstance
      inferInstance (ratFunc_isFunctionField p) r hrp)
    (fun p _ r hr hrp => EoN_fixesAtMostOnePlace p (ZMod p) (RatFunc (ZMod p)) Fact.out inferInstance
      inferInstance (ratFunc_isFunctionField p) r hr hrp)
    (fun p _ r hr hrp => centralizerFixesFixedPlaces_of_isFunField p (ZMod p) (RatFunc (ZMod p)) Fact.out inferInstance
      inferInstance (ratFunc_isFunctionField p) r hr hrp)
    (fun p l ka K _ _ _ _ _ hK hp hl hpl F hFd r _ hrp =>
      tameInertiaGenerator_of_finiteDimensional p l ka K hK hp hl hpl F hFd r hrp)
    hB4 inertiaSylowGeneratorTransfer_holds cK3Leaf_holds inertiaPartnerDichotomy_holds associatedPlacesAgree_holds frobeniusPartnerConjStabilizer_holds frobeniusValueComparison_holds
    inertiaKummerVanishingSylow_holds degreeForcesProjectiveLinePlace_holds

end G
end PadicSections

end
