import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerDescent.CornerInverse
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerDescent.NonscalarLevel
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerDescent.TraceIdentity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem BBack2_holds : BBack2 := by
  intro p _ K _ X _ hX om hom j W0 Mv hW hMv hTg Md Mu Mt hMd hMu hMt PP _ la hla htr iom G _ _ ac ch
    hsym D hD k hk1 hk2 hk3
  have hD' := hD
  obtain ⟨hJe, hee, -, -, hr2, hr1', hr1, hrm, hund, -, hHH, hHs, -, -, hpi, -, -, -, -⟩ := hD'
  refine ⟨fun κ => D.e.Bd κ, D.e.TargetEndomorphism, fun κ => (D.real (D.ia k)).Bd κ, (D.real (D.ia k)).TargetEndomorphism,
    ?_, ?_, fun κ => ⟨congrArg (fun B => B.Bd κ) hee, congrArg (fun B => B.Bd κ) (hund _).1⟩,
    fun j' κ => ⟨congrArg (fun B => B.TargetEndomorphism j' κ) hee, congrArg (fun B => B.TargetEndomorphism j' κ) (hund _).1⟩,
    fun g gv hg => cornerInverse_inv ch la (Slj X j) hMd.2.1 hMu.2.1 hMt.2.1 hMv.2.1 D.Mo D.HH D.ia D.real D.e
      hJe hee hr1 hrm (fun a => (hund a).1) hHH hHs g gv hg, hr2, hr1',
    exists_level_ne_smul_of_not_scalar hW Mv (D.e.TargetEndomorphism j) ((D.real (D.ia k)).TargetEndomorphism j) (fun κ => congrArg (fun B => B.TargetEndomorphism j κ) hee)
      D.bv (D.pi k) (fun κ => hpi k κ) hk1,
    trivialCharacter_tr ch la ac iom hMd hMu hMt hMv htr D hD k hk2 hk3⟩
  · intro κ₀
    obtain ⟨u, h0, hs, hR⟩ := hJe κ₀
    exact ⟨u, h0, hs, fun κ hκ => ⟨(hR.2.2 κ hκ).1, (hR.2.2 κ hκ).2.2.2⟩⟩
  · intro κ₀
    obtain ⟨u, h0, hs, hR⟩ := hHH k κ₀
    exact ⟨u, h0, hs, fun κ hκ => ⟨(hR.2.2 κ hκ).1, (hR.2.2 κ hκ).2.2.2⟩⟩

end Hzk
end G
end PadicSections
