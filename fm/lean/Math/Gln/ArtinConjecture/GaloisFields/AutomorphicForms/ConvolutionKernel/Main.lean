import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.KernelContinuity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.RationalPointCounting
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open MeasureTheory NumberField
namespace ArtinGaloisProofs.AutomorphicKernelBound
open ArtinGalois.AdelicMeasuresSpectralDensities

theorem main : ArtinGalois.BaseChangeLemmaOfInputs.SpectralKernelClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.SpectralKernelClaim ArtinGalois.AdelicMeasuresSpectralDensities.Ker ArtinGalois.AdelicMeasuresSpectralDensities.ForallCMFieldData
  intro k _ _ _ r Z hr Sg β hβ
  have hc : Continuous β := (hβ.1 []).1
  have hs : HasCompactSupport β := hβ.2.2.1
  have i1 : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  have i2a : T2Space (InfiniteAdeleRing k) := inferInstanceAs (T2Space ((v : InfinitePlace k) → v.Completion))
  have i2 : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  have i3 : LocallyCompactSpace (RamanujanSelberg.G k r) := SymplecticTransfer.gl_closedEmb.locallyCompactSpace
  have i4 : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have i5 := Z.h
  have i6 : Countable (RationalGeneralLinear k r) := (MonoidHom.rangeRestrict_surjective _).countable
  obtain ⟨κ, hκc, hκi, Kb, Kb0, hκn⟩ := ker_abs (μ := Z.μ) (Γ := RationalGeneralLinear k r) (D := Z.D) finite_GQ_mem_of_isCompact hc hs Z.fd
  refine ⟨κ, hκc, fun w hw hinv hL2 g => hκi w hw (fun a x => hinv a x) hL2 g, fun Ω hΩ => ?_⟩
  obtain ⟨c, p, c0, hcnt⟩ := cnt_bd hΩ hs
  refine ⟨p, Real.sqrt (c * Kb), fun a ha b hb g hg => ?_⟩
  have H1 : 1 ≤ htI g := one_le_ht g
  have Hp : 1 ≤ htI g ^ p := one_le_pow₀ H1
  calc ‖κ (a * g * b)‖ ≤ Real.sqrt (cnt (RationalGeneralLinear k r) (ConjugatedQuotientSet (a * g * b) (tsupport β)) * Kb) := hκn _
    _ ≤ Real.sqrt (c * htI g ^ p * Kb) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hcnt a ha b hb g hg) Kb0)
    _ = Real.sqrt (c * Kb) * Real.sqrt (htI g ^ p) := by
        rw [show c * htI g ^ p * Kb = (c * Kb) * htI g ^ p by ring, Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt (c * Kb) * htI g ^ (p : ℝ) := by
        rw [Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
        nlinarith

end ArtinGaloisProofs.AutomorphicKernelBound

theorem ArtinGalois.BaseChangeLemmaOfInputs.cKer_holds : ArtinGalois.BaseChangeLemmaOfInputs.SpectralKernelClaim := ArtinGaloisProofs.AutomorphicKernelBound.main
