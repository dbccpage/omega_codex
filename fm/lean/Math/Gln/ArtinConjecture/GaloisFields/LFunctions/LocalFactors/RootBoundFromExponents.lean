import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InverseRootBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.InverseRootBound

theorem rootBound_of_exponentBound (h : ArtinGalois.PW.MSd) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.RootBd := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.RootBd
  intro k _ _ k' L K _ _ hS T R π hR w α hα
  have hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm π.out.1 := π.out.2
  have h1 := h k π.out.1 hN w α hα
  have hn : π.out.1.n ≤ R := hR
  have hq : (1 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
    have : Ideal.absNorm w.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have he : (1 : ℝ) / 2 - 1 / ((π.out.1.n : ℝ) ^ 2 + 1) ≤ 1 / 2 - ArtinGalois.AsaiFamilyMasses.th R := by
    unfold ArtinGalois.AsaiFamilyMasses.th
    have h2 : ((π.out.1.n : ℝ)) ≤ (R : ℝ) := by exact_mod_cast hn
    have h3 : (π.out.1.n : ℝ) ^ 2 + 1 ≤ (R : ℝ) ^ 2 + 1 := by
      have : (0 : ℝ) ≤ π.out.1.n := Nat.cast_nonneg _
      nlinarith
    have h4 : 1 / ((R : ℝ) ^ 2 + 1) ≤ 1 / ((π.out.1.n : ℝ) ^ 2 + 1) :=
      one_div_le_one_div_of_le (by positivity) h3
    linarith
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hq he)

end ArtinGaloisProofs.InverseRootBound
