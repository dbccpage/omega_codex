import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.SquareSummability
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.EulerProductComparison.rankinSelberg_log_convergence : ArtinGalois.EulerProductComparison.I0N := by
  unfold ArtinGalois.EulerProductComparison.I0N ArtinGalois.EulerProductComparison.I0
  intro hT k _ _ f g hf hg z hz
  exact Summable.of_norm_bounded
    (((ArtinGaloisProofs.i0.summable_B_of_pos hT f hf z.re hz).add (ArtinGaloisProofs.i0.summable_B_of_pos hT g hg z.re hz)).div_const 2) (ArtinGaloisProofs.i0.norm_tm_le_half_add f g z)
