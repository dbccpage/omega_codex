import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.TopDegree
import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.NonzeroIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z MeasureTheory
open scoped Classical

theorem ArtinGalois.ConeIntegralRelativeDegree.bumpEx_holds : ArtinGalois.ConeIntegralRelativeDegree.BumpEx := by
  unfold ArtinGalois.ConeIntegralRelativeDegree.BumpEx
  intro K _ _ N X c hS hc hc'
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast X.pos
  have hc1 : c < 1 := by
    refine hc'.trans ?_
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨bx, br, hB⟩ := ArtinGaloisProofs.z4bump.isComponentBallChoice_ex X hc1
  obtain ⟨D₁, hD₁⟩ := ArtinGaloisProofs.StabilizerFiniteness.exists_FD X
  refine ⟨ArtinGaloisProofs.z4bump.FundamentalDomainWithBalls X bx br D₁, ArtinGaloisProofs.z4bump.D_FD hB hD₁, fun b =>
    ⟨fun z => ((ArtinGaloisProofs.z4bump.BumpOrbitSum X bx br (ArtinGaloisProofs.z4bump.rep X b) z : ℝ) : ℂ), ?_, ?_, ?_,
      ArtinGaloisProofs.z4bump.int_ne hB hD₁ b⟩⟩
  · intro a
    exact Complex.continuous_ofReal.comp_continuousOn (ArtinGaloisProofs.z4bump.Fs_cont hB _ a)
  · intro g z
    show ((ArtinGaloisProofs.z4bump.BumpOrbitSum X bx br (ArtinGaloisProofs.z4bump.rep X b) (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) : ℝ) : ℂ) = _
    rw [ArtinGaloisProofs.z4bump.Fs_inv]
  · intro z hz
    show ((ArtinGaloisProofs.z4bump.BumpOrbitSum X bx br (ArtinGaloisProofs.z4bump.rep X b) z : ℝ) : ℂ) = 0
    rw [ArtinGaloisProofs.z4bump.Fs_short hB hS _ hz, Complex.ofReal_zero]
