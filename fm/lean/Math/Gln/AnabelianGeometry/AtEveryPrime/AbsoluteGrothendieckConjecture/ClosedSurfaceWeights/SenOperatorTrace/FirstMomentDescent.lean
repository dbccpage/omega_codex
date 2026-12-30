import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.FirstMomentDescent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.Assembly

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem firstMomentSubHaarOrderOne_of_interpolation_atEveryPrime (hI : gt_InterpT_Cut_atEveryPrime p) : firstMomentSubHaarOrderOneAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL Q₁ Ha hQ₁ hHa V hV
  have hpr : Continuous pr := hL.2.2.1
  have hsurj : Function.Surjective pr := hL.2.2.2.1
  have hVt : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hV.preimage hpr
  obtain ⟨d, gt, hgt⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Ph hL.1 ⟨_, _, hL.2.1⟩ (V.comap pr) hVt
  have hF : IsFreeProPBasis p (V.comap pr) d gt := hgt
  have hAb : HasAbelianisationCoordinates p V :=
    AbsoluteGrothendieck.SecondMomentDistributions.MM.hasAbelianisationCoordinates_of_surface p hV (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV)
  obtain ⟨C, hC⟩ := hI H0 F ρ hG Ph g gen pr ρt e hL Q₁ Ha hQ₁ hHa V d gt hV hF
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine ⟨d + ⌈max C 0⌉₊, fun n d0 hd0 f hf => ?_⟩
  obtain ⟨P, hPT, hPG, hPv⟩ := hC n
  calc _ ≤ (p : ℝ) ^ d * (p : ℝ) ^ ((n : ℝ) + C) :=
        AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces.norm_index_mul_distribution_indicator_le p pr hpr hsurj V hV hAb hF n (Q₁ - Ha) P _ hPT hPG hPv d0 hd0 f hf
    _ ≤ (p : ℝ) ^ (1 * n + (d + ⌈max C 0⌉₊)) := by
      rw [← Real.rpow_natCast (p : ℝ) d, ← Real.rpow_add hp0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      push_cast
      have h1 := Nat.le_ceil (max C 0)
      have h2 := le_max_left C 0
      linarith

theorem galois_senOperatorTraceEqOne_of_interpolation_atEveryPrime (hHaar : existsHaarDistributionAtEveryPrime p) (hI : gt_InterpT_Cut_atEveryPrime p) : GaloisSenOperatorTraceEqOneAtEveryPrime p :=
  AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace.galois_senOperatorTraceEqOne_of_firstMomentSubHaarOrderOne_atEveryPrime p hHaar (firstMomentSubHaarOrderOne_of_interpolation_atEveryPrime p hI)

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
