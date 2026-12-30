import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.IdempotentTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.IsotypicTraceKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.NormalCore

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.WeightPowerSumIdentity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem id_main : AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceTraceIdentity p := by
  have hTH : SurfaceSenOperatorExists p := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main p
  intro H0 F _ _ _ _ _ _ ρ hG j Q _ hQ V hV χ hχ ψ' hψ' hψχ e ks hW
  have hKo : IsOpen ((AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ' : Subgroup F) : Set F) :=
    hV.inter (ψ'.isLocallyConstant.isOpen_fiber 1)
  obtain ⟨hNo, hNn, hNK⟩ := normalCore_isOpen_normal_le (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ') hKo
  obtain ⟨hfd, hTh, -, -, hc⟩ := hTH H0 F ρ hG _ hNn hNo
  have := hfd
  have hNV : (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ').normalCore ≤ V := fun x hx => (hNK hx).1
  have hN1 : ∀ n ∈ (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.characterKernel₂ p V ψ' hψ').normalCore, ψ' n = 1 := fun x hx => (hNK hx).2
  obtain ⟨E, hE, hE1, hE2⟩ := id_key p ρ j Q hQ V ψ' hψ' _ hNn hNo hNV hN1
    (fun d => ⟨(hc d).1, (hc d).2.1⟩)
  obtain ⟨f, hind, hspan, hf⟩ := id_res p ρ V hV χ hχ ψ' hψ' hψχ e ks hW _ hNn hNo hNV hN1
    (fun H hK => id_keep p ρ V χ ψ' hψ' hψχ H hK) _ (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.senOp_spec_of_exists p hTh)
  rw [hE]
  exact id_trace _ _ (idW p V _ ψ') f _ hE1 hE2 hspan hind hf j

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.WeightPowerSumIdentity
