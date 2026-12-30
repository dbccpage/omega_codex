import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart01
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.BoundedConductorCount
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.PW.rankStarCountOfInput_holds : ArtinGalois.PW.RankStarCountOfInput := by
  unfold ArtinGalois.PW.RankStarCountOfInput
  intro hB41
  unfold ArtinGalois.PW.RankAndCountingBounds
  intro _ _ hBTZ _ _ _ _ _ _ k k' L K _ _ _ _ hS T hk
  refine ⟨0, fun A _ => ?_⟩
  obtain ⟨C0, c0, hc⟩ := ArtinGaloisProofs.a4a.count hBTZ k (2 * A + 1)
  refine ⟨max 1 C0, le_max_left _ _, fun C₁ Tw n gc D => ?_⟩
  intro W c
  refine ⟨fun π => ⟨π.out.1.pos, ArtinGaloisProofs.a4a.cond_ge_one π.out.1⟩,
    fun π => (hB41 k k' L K hS T gc hk).2 π, ⟨max c0 0, fun Q hQ => ?_⟩⟩
  obtain ⟨hfin, hcard⟩ := hc Q hQ
  refine ⟨hfin, ?_⟩
  have hQC : Q ^ C0 ≤ Q ^ (max 1 C0) := Real.rpow_le_rpow_of_exponent_le hQ (le_max_right _ _)
  have hpos : 0 ≤ Q ^ C0 := Real.rpow_nonneg (by linarith) _
  calc _ ≤ c0 * Q ^ C0 := hcard
    _ ≤ max c0 0 * Q ^ C0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    _ ≤ max c0 0 * Q ^ (max 1 C0) := mul_le_mul_of_nonneg_left hQC (le_max_right _ _)
