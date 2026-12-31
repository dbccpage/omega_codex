import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.ValuationCounting

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rootOfUnityProductNormBound_holds : RootOfUnityProductNormBound p := by
  intro e ζ hζ he u hu
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hprod : ‖∏ a ∈ Finset.Icc 1 u, (ζ ^ a - 1)‖ =
      ∏ a ∈ Finset.Icc 1 u, (p : ℝ) ^ (-(1 : ℝ) / ((p ^ (e - padicValNat p a)).totient : ℝ)) := by
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    exact rho_main e ζ hζ a (by omega) (by omega)
  rw [hprod, ← Real.rpow_sum_of_pos (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hs := rho_sum_le p e u (by omega) hu
  have : ∑ a ∈ Finset.Icc 1 u, -(1 : ℝ) / ((p ^ (e - padicValNat p a)).totient : ℝ) =
      -∑ a ∈ Finset.Icc 1 u, (1 : ℝ) / ((p ^ (e - padicValNat p a)).totient : ℝ) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro a _; rw [neg_div]
  rw [this]
  linarith

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
