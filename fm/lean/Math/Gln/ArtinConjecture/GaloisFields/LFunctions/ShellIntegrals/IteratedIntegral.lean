import Gln.ArtinConjecture.GaloisFields.LFunctions.ShellIntegrals.Integrability
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralContinuity
variable {x : LF}

variable {k : ℕ}

theorem exp_id (r : ℝ) (hr : 0 < r) (e n : ℂ) :
    ((r⁻¹ : ℝ) : ℂ) ^ e * ((r : ℝ) : ℂ) ^ n = (r : ℂ) ^ (n - e) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_sub _ _ (by exact_mod_cast hr.ne'),
    div_eq_mul_inv, mul_comm]

theorem apply_diagonal_mul_eq_integral_prod {D : Ms x} {W : x.G (k + 2) → ℂ} {Φ : Fn x (k + 2)} (s : ℂ) (a : Fin (k + 2) → ℤ)
    (kk : RamanujanSelberg.KO x.v (k + 2)) :
    ev (fun g : x.G (k + 2) => W g *
      (‖(g⁻¹).val.det‖ : ℂ) ^ (s + (((k + 2 : ℕ) : ℂ) - 1) / 2) * ((‖g.val.det‖ : ℂ) ^ ((k + 2 : ℕ) : ℂ) *
        ∫ c, psiL D c * Φ (cm c * g.val) ∂Measure.pi fun _ => D.dx))
      (diagonal (fun i => (D.ϖ ^ a i).val) * kk.1.val) =
    ∫ p, ShellIntegrandInCoordinates₂ D W Φ s a kk p.1 p.2 ∂(D.dx.prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) := by
  have := D.haar
  set g : x.G (k + 2) := UniformizerPowerGL D a * kk.1 with hgdef
  have hg : diagonal (fun i => (D.ϖ ^ a i).val) * kk.1.val = g.val := by
    rw [hgdef, Units.val_mul, val_Pg_eq_pw]; rfl
  rw [hg, ArtinGaloisProofs.GodementJacquetCases.ev_val]
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => x.K) 0)
      (Measure.pi fun _ : Fin (k + 2) => D.dx) (D.dx.prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => D.dx) 0
  have hint : ∫ c, psiL D c * Φ (cm c * g.val) ∂Measure.pi (fun _ : Fin (k + 2) => D.dx) =
      ∫ p, (D.ψ (p.2 (Fin.last k)) : ℂ) * Φ (cm (Fin.cons p.1 p.2 : Fin (k + 2) → x.K) * g.val)
        ∂(D.dx.prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) := by
    rw [← hmp.integral_comp']
    congr 1
    funext c
    conv_lhs => rw [← Fin.cons_self_tail c, psiL_cons_eq_last]
    simp [MeasurableEquiv.piFinSuccAbove_apply]
  have hr : ‖g.val.det‖ = ‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖ := by
    rw [hgdef, Units.val_mul, det_mul, norm_mul, norm_det_integralGL, mul_one, val_Pg_eq_pw]
  have hr0 : 0 < ‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖ := norm_pos_iff.2 (det_pw_ne_zero D a)
  have hinv : ‖(g⁻¹).val.det‖ = ‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, hr]
  have hF : ∀ p : x.K × (Fin (k + 1) → x.K), ShellIntegrandInCoordinates₂ D W Φ s a kk p.1 p.2 =
      (W g * (‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖ : ℂ) ^ (((k + 2 : ℕ) : ℂ) - (s + (((k + 2 : ℕ) : ℂ) - 1) / 2))) *
        ((D.ψ (p.2 (Fin.last k)) : ℂ) * Φ (cm (Fin.cons p.1 p.2 : Fin (k + 2) → x.K) * g.val)) := fun p => by
    unfold ShellIntegrandInCoordinates₂; rw [← hgdef]; ring
  rw [integral_congr_ae (ae_of_all _ hF), integral_const_mul, ← hint, hinv, hr]
  rw [← exp_id _ hr0]
  ring

theorem shellIntegralUnfolding_main {D : Ms x} {W : x.G (k + 2) → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 2)} (s : ℂ)
    (a : Fin (k + 2) → ℤ) (hE : IsElementaryFunction D f m Φ) (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hK : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    TorusShellTerm D W Φ s a = ∫ t, ArtinGalois.ShellFunctionIntegrals.ShellUnipotentIntegral₂ D W Φ s a t ∂D.dx := by
  have := D.haar
  have := D.haarK (k + 2)
  have hL : ∀ t, ArtinGalois.ShellFunctionIntegrals.ShellUnipotentIntegral₂ D W Φ s a t = ArtinGalois.ShellFunctionIntegrals.wt x a *
      ∫ kk, ∫ v, ShellIntegrandInCoordinates₂ D W Φ s a kk t v ∂Measure.pi (fun _ : Fin (k + 1) => D.dx) ∂D.dk (k + 2) := fun t => by
    unfold ArtinGalois.ShellFunctionIntegrals.ShellUnipotentIntegral₂
    congr 1
    refine integral_congr_ae (ae_of_all _ fun kk => ?_)
    exact integral_congr_ae (ae_of_all _ fun v => Ft_uL_eq_of_left_equivariant s a hW kk t v)
  rw [integral_congr_ae (ae_of_all _ hL), integral_const_mul]
  unfold TorusShellTerm ArtinGalois.ShellFunctionIntegrals.wt
  congr 1
  rw [integral_congr_ae (ae_of_all _ fun kk => apply_diagonal_mul_eq_integral_prod s a kk)]
  have h1 : ∀ kk : RamanujanSelberg.KO x.v (k + 2), ∫ p, ShellIntegrandInCoordinates₂ D W Φ s a kk p.1 p.2 ∂(D.dx.prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) =
      ∫ t, ∫ v, ShellIntegrandInCoordinates₂ D W Φ s a kk t v ∂Measure.pi (fun _ : Fin (k + 1) => D.dx) ∂D.dx :=
    fun kk => integral_prod _ (integ_slice s a hE hK kk)
  rw [integral_congr_ae (ae_of_all _ h1)]
  exact integral_integral_swap (integ_all s a hE hK).integral_prod_left

end ArtinGaloisProofs.ShellIntegralContinuity
