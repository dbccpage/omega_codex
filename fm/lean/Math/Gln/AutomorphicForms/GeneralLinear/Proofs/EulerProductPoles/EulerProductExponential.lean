import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ExponentialOfSeries

open Complex Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductExponential
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → EulerProductPoles.St_eul := by
  intro hq1 hq2 k _ _ n
  have hq := (hq1 k).1
  have hsum := hq2 k
  refine ⟨∑' p : PlaceExponentPair k, B n p, ?_⟩
  intro S γ L hγ hL
  refine ⟨fun s hs => at_point hq hsum hγ hL hs, fun s hs => ?_⟩
  have hs2 : 2 < s.re := by linarith
  obtain ⟨-, -, hsumL⟩ := at_point hq hsum hγ hL hs2
  have hBs := (B_summable hq hsum n).hasSum
  have h1 : ‖-logDeriv L s‖ ≤ ∑' p, B n p :=
    hsumL.norm_le_of_bounded hBs (fun p => norm_lw_mul_cpow_neg_le hq hγ p hs)
  rw [norm_neg] at h1
  have hG : ‖∑' p : PlaceExponentPair k, T S γ p s‖ ≤ ∑' p, B n p :=
    (T_summable hq hsum hγ hs2).hasSum.norm_le_of_bounded hBs
      (fun p => (T_bound hq hγ p (by norm_num) hs).trans (U_le_B hq n p))
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hG)
  refine ⟨h1, ?_, ?_⟩
  · rw [L_eq hq hsum hγ hL hs2, Complex.norm_exp]; exact Real.exp_le_exp.2 hre.1
  · rw [L_eq hq hsum hγ hL hs2, Complex.norm_exp]; exact Real.exp_le_exp.2 hre.2

end GeneralLinearForms.Proofs₂.EulerProductExponential
