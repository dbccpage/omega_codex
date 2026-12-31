import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.LocalIntegralConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SignInvariance

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ConverseZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips GeneralLinearForms.Proofs₂.ConverseZetaIntegrandSign

theorem plus (hcv : ArchimedeanParameters.LocalIntegralConvergenceFarRight) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (hν : NuK ν) (W : GL (Fin (m + 1)) ℝ → ℂ) (W' : GL (Fin m) ℝ → ℂ)
    (hW : IsWhittakerTypeWithGauges 1 W) (hW' : IsWhittakerTypeWithGauges (-1) W') : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → INi volume ν (archZetaIntegrand m.le_succ W W' s) := by
  obtain ⟨σ, h⟩ := hcv ℝ volume inferInstance m (m + 1) m.le_succ ν hν W W' (fun _ => 1) hW hW' continuous_const
    (Or.inl ⟨m.lt_succ_self, 1, fun _ => by simp⟩)
  exact ⟨σ, fun s hs => by simpa only [mul_one] using h s hs⟩

theorem main : ArchimedeanParameters.LocalIntegralConvergenceFarRight → RealLocalIntegralConverges := by
  intro hcv m ν hν c W W' hW hW' hc
  rcases hc with rfl | rfl
  · exact plus hcv m ν hν W W' hW hW'
  · have hm := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main
    have := hν.1
    have w1 := wt_sign (wt_cen m hW)
    have w2 := wt_sign (wt_cen m hW')
    rw [neg_neg] at w1 w2
    obtain ⟨σ, h⟩ := plus hcv m ν hν _ _ w1 w2
    refine ⟨σ, fun s hs => ?_⟩
    refine iwasawaIntegrable_of_diagonalSign_mul ν _ (fun i : Fin m => (-1) ^ (m + i.val)) (fun i => by simp) (fun i => by simp [← mul_pow]) ?_
    have e : (fun x => archZetaIntegrand m.le_succ W W' s (dg (fun i : Fin m => (-1) ^ (m + i.val)) * x)) =
        archZetaIntegrand m.le_succ (fun g => W (dg (fun _ => (-1) ^ m) * (dg sg * g))) (fun g => W' (dg (fun _ => (-1) ^ m) * (dg sg * g))) s := by
      funext x
      unfold archZetaIntegrand
      have k1 : dg (fun _ => (-1) ^ m) * (dg sg * up m.le_succ x) = up m.le_succ (dg (fun i : Fin m => (-1) ^ (m + i.val)) * x) := by
        have : (dg sg : GL (Fin (m + 1)) ℝ) = _ := id1 hm m
        rw [this, map_mul, mul_assoc, ← mul_assoc, diagonal_neg_one_pow_mul_self, one_mul]
      have k2 : dg (fun _ => (-1) ^ m) * (dg sg * x) = dg (fun i : Fin m => (-1) ^ (m + i.val)) * x := by
        have : (dg sg : GL (Fin m) ℝ) = _ := id2 hm m
        rw [this, mul_assoc, ← mul_assoc, diagonal_neg_one_pow_mul_self, one_mul]
      beta_reduce
      rw [k1, k2]
      congr 1
      unfold mp md
      rw [Units.val_mul, Matrix.det_mul, norm_mul]
      have : ‖(dg (fun i : Fin m => (-1 : ℝˣ) ^ (m + i.val))).val.det‖ = 1 := by
        simp [dg, Matrix.det_diagonal, Finset.prod_pow]
      rw [this, one_mul]
    rw [e]
    exact h s hs

end GeneralLinearForms.Proofs₂.ConverseZetaConvergence
