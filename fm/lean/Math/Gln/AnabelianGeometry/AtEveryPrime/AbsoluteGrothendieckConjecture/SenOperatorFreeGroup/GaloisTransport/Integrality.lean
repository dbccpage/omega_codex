import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.Integrality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements

namespace AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem link_main_atEveryPrime (hTH : TH_Cut_atEveryPrime p) : CharacterTransformIntegralAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG j Q hQ V hV ψ hψ
  have hKo : IsOpen ((characterKernel₂ p V ψ hψ : Subgroup F) : Set F) :=
    hV.inter (ψ.isLocallyConstant.isOpen_fiber 1)
  obtain ⟨hNo, hNn, hNK⟩ := normalCore_isOpen_normal_le (characterKernel₂ p V ψ hψ) hKo
  obtain ⟨hfd, hTh, -, hSx, hc⟩ := hTH H0 F ρ hG _ hNn hNo
  exact inPadicInt_index_mul_moment p ρ j Q hQ V ψ hψ _ hNn hNo (fun x hx => (hNK hx).1) (fun x hx => (hNK hx).2)
    hfd hTh hSx hc

end

end AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
