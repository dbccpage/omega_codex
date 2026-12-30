import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.AtAlgebraicClosure

namespace PadicSections
namespace G

theorem unramifiedCharLift_of_parts (hB : KummerPicardCorrespondence) (hG : GeneratedGroupIsGeomGroup) (hO : OpenSubgroupContainsOpenNormal)
    (hT : UnramifiedCharLiftTransport) : UnramifiedCharLifting :=
  hT (unramifiedCharLiftAtClosure_of_kummerPicard hB hG hO)

end G
end PadicSections
