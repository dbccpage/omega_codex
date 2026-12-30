import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.NonconstantReduction

noncomputable section

namespace PadicSections
namespace G

theorem nonconstantKummerPowerMatch_of_openImage (hO : OpenImageInTameExtension) (hK : KummerPowerMatchMoebius) (hF : ConstantsInFiniteField)
    (hNC : KummerMatchFunctionNonconstant) : NonconstantKummerPowerMatch := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hKf th a hin ha c hc
  obtain ⟨j', N, f, hj', hN1, hf0, hfadj, hk⟩ :=
    kummerPowerMatchLinear_of_moebius hO hK hF hC hN hH h0 p l hl hpl F K' hKf th a hin ha c hc
  exact ⟨j', N, f, hj', hN1, hf0,
    hNC p K' th (hO hC hN hH h0 p l hl hpl F K' hKf th a hin) c hc j' N f hj' hN1 hk, hfadj, hk⟩

end G
end PadicSections
