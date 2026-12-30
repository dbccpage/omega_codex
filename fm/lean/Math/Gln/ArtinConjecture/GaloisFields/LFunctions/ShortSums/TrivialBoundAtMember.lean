import Gln.ArtinConjecture.GaloisFields.LFunctions.ShortSums.MonomialExpansion
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Short
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.CutoffMomentBound ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ} {N : ℕ} {KD : ℝ}

theorem sigma_le (W : TowerWithFamilies B) : 0 < ArtinGalois.A9.σ W ∧ ArtinGalois.A9.σ W ≤ 1 := by
  obtain ⟨ha, hd0, hd, -, -, -, hA⟩ := consts B
  have hN : (1 : ℝ) ≤ W.N := by exact_mod_cast (show 1 ≤ W.N by unfold TowerWithFamilies.N; omega)
  refine ⟨div_pos hd0 (by linarith), (div_le_one (by linarith)).2 ?_⟩
  nlinarith

theorem upTo_mem (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) {Y : ℝ} {μ : B.P →₀ ℕ} :
    μ ∈ upTo hM ax Y ↔ (len μ : ℝ) ≤ Y := by simp [upTo]

theorem log_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (hX : 0 < W.X i) {μ : B.P →₀ ℕ}
    (h : (len μ : ℝ) ≤ W.X i ^ (A₁ B : ℝ)) :
    |Real.log (len μ)| ≤ (A₁ B : ℝ) * ArtinGalois.A9.lX W i := by
  have hl : (1 : ℝ) ≤ len μ := by exact_mod_cast ((hM B.toPlaces ax.pl).2.2.2.1 μ μ).2.1
  rw [abs_of_nonneg (Real.log_nonneg hl)]
  refine (Real.log_le_log (by linarith) h).trans_eq ?_
  rw [Real.log_rpow hX]; rfl

theorem act_part (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (L : LargenessConditions W i) {x : ℕ} (hx : x ≤ 3 * aa B + 5)
    (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (z : W.Pt i) {R : ℝ}
    (hR : ∑ μ ∈ upTo hM ax (W.X i ^ (A₁ B : ℝ)), ‖mono W.φ μ * MvPowerSeries.coeff μ Φ z‖ ≤ R) :
    ArtinGalois.A9.ExpSum (ArtinGalois.A9.σ W) (A₁ B * ArtinGalois.A9.lX W i) R fun u => ArtinGalois.A9.act W i (ArtinGalois.A9.ηP W i x) Φ u z := by
  have hX : 0 < W.X i := zero_lt_one.trans L.X1
  obtain ⟨ha, -, -, -, -, -, hA⟩ := consts B
  have hlog : (x : ℝ) * ArtinGalois.A9.lX W i + 1 ≤ Real.log (W.X i ^ (A₁ B : ℝ)) := by
    rw [Real.log_rpow hX]
    show (x : ℝ) * ArtinGalois.A9.lX W i + 1 ≤ (A₁ B : ℝ) * ArtinGalois.A9.lX W i
    have : (x : ℝ) ≤ 3 * aa B + 5 := by exact_mod_cast hx
    nlinarith [L.lX]
  refine expSum_of (upTo hM ax (W.X i ^ (A₁ B : ℝ))) (fun μ => Real.log (len μ))
    (fun μ => ArtinGalois.A9.ηP W i x (Real.log (len μ)) * (mono W.φ μ * MvPowerSeries.coeff μ Φ z))
    (fun μ hμ => log_le hM ax hX ((upTo_mem hM ax).1 hμ)) ?_ fun u hu => ?_
  · refine (Finset.sum_le_sum fun μ _ => ?_).trans hR
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_etaP_le_one_and_eq_zero i x _).1
  · show ArtinGalois.A9.act W i (ArtinGalois.A9.ηP W i x) Φ u z = _
    rw [act_eq hM ax i x (Real.rpow_pos_of_pos hX _) hlog, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mono_sh' hM ax.pl]
    rw [show -(((Real.log (len μ) : ℝ) : ℂ) * u) = -(u * (Real.log (len μ) : ℂ)) by ring]
    ring

theorem q_part (E : Env W c i e₂ N KD) (L : LargenessConditions W i) {h : ℕ}
    (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (e₄ : ℝ) (ζ : ℝ → ℂ)
    {M : ℝ} (hPb : ∀ (t : ArtinGalois.A9.LineParameters h) p, ‖ArtinGalois.A9.Θφ W i (ArtinGalois.A9.σ W : ℂ) t p‖ ≤ M * nm p)
    (hQb : ∀ (t : ArtinGalois.A9.LineParameters h) p, ‖ArtinGalois.A9.Θψ W i ψ (ArtinGalois.A9.σ W : ℂ) t p‖ ≤ M * nm p) {I₀ R S₀ : ℝ}
    (hGi : Integrable (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ (ArtinGalois.A9.σ W : ℂ)))
    (hGb : (∫ t, ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ (ArtinGalois.A9.σ W : ℂ) t‖) ≤ I₀) (hI₀ : 0 ≤ I₀)
    (hL : ∀ u : ℂ, u.re = ArtinGalois.A9.σ W → ∀ μ : B.P →₀ ℕ, W.X i ^ (A₁ B : ℝ) < len μ →
        ∫ t, ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t * mono (ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) μ = 0) (z : W.Pt i)
    (hR : ∑ μ ∈ upTo E.hM E.hW (W.X i ^ (A₁ B : ℝ)),
      ‖mono (fun p : B.P => ((2 * M * nm p : ℝ) : ℂ)) μ * MvPowerSeries.coeff μ (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) z‖ ≤ R)
    (hS₀ : ‖ζ 0 * ss W.S vdm h ψ η j‖ ≤ S₀) :
    ArtinGalois.A9.ExpSum (ArtinGalois.A9.σ W) (A₁ B * ArtinGalois.A9.lX W i) (W.X i ^ (A₁ B : ℝ) * I₀ * R + S₀)
      fun u => ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z := by
  have hM := E.hM
  have hB := E.hB
  have hX : 0 < W.X i := zero_lt_one.trans L.X1
  set S := upTo E.hM E.hW (W.X i ^ (A₁ B : ℝ)) with hSdef
  set σ := ArtinGalois.A9.σ W with hσdef
  set G := ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ (σ : ℂ) with hG
  set P : ArtinGalois.A9.LineParameters h → B.P → ℂ := fun t => ArtinGalois.A9.Θφ W i (σ : ℂ) t with hP
  set Q : ArtinGalois.A9.LineParameters h → B.P → ℂ := fun t => ArtinGalois.A9.Θψ W i ψ (σ : ℂ) t with hQ
  have hPm : ∀ p, Measurable fun t => P t p := fun p => by
    simp only [hP, ArtinGalois.A9.Θφ, Pi.sub_apply, sh, cpow_exp hM hB, ArtinGalois.A9.lυ, ArtinGalois.A9.lα]
    exact (by fun_prop : Continuous _).measurable
  have hQm : ∀ p, Measurable fun t => Q t p := fun p => by
    simp only [hQ, ArtinGalois.A9.Θψ, Pi.sub_apply, sh, ArtinGalois.A9.az, Finset.sum_apply, cpow_exp hM hB, ArtinGalois.A9.lυ,
      ArtinGalois.A9.lz, ArtinGalois.A9.lα]
    exact (by fun_prop : Continuous _).measurable
  choose n ν g hν hgm hgb hge using fun μ => mono_expand hM hB P Q M hPm hQm hPb hQb μ
  have hgi : ∀ μ k, Integrable fun t => G t * g μ k t := fun μ k =>
    hGi.mul_bdd (hgm μ k).aestronglyMeasurable (c := ‖mono (fun p : B.P => ((2 * M * nm p : ℝ) : ℂ)) μ‖)
      (ae_of_all _ fun t => (Finset.single_le_sum (f := fun k => ‖g μ k t‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ k)).trans (hgb μ t))
  let v : Option (Σ μ : B.P →₀ ℕ, Fin (n μ)) → ℝ := fun o => o.elim 0 fun q => ν q.1 q.2
  let f : Option (Σ μ : B.P →₀ ℕ, Fin (n μ)) → ℂ := fun o => o.elim (-(ζ 0 * ss W.S vdm h ψ η j)) fun q =>
    (∫ t, G t * g q.1 q.2 t) * MvPowerSeries.coeff q.1 (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) z * exp ((ν q.1 q.2 : ℂ) * σ)
  refine expSum_of (Finset.insertNone (S.sigma fun μ => (Finset.univ : Finset (Fin (n μ))))) v f ?_ ?_ ?_
  · intro o ho
    rcases o with _ | ⟨μ, k⟩
    · simpa [v] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (A₁ B)) (by linarith [L.lX] : (0 : ℝ) ≤ ArtinGalois.A9.lX W i)
    · simp only [Finset.some_mem_insertNone, Finset.mem_sigma] at ho
      refine (hν μ k).trans ((le_abs_self _).trans (log_le hM E.hW hX ((upTo_mem hM E.hW).1 ho.1)))
  · rw [Finset.sum_insertNone, Finset.sum_sigma, add_comm]
    refine add_le_add ?_ (by simpa [f] using hS₀)
    refine le_trans (Finset.sum_le_sum (g := fun μ => W.X i ^ (A₁ B : ℝ) * I₀ *
      ‖mono (fun p : B.P => ((2 * M * nm p : ℝ) : ℂ)) μ * MvPowerSeries.coeff μ (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) z‖) fun μ hμ => ?_) ?_
    · have hexp : ∀ k, ‖exp ((ν μ k : ℂ) * σ)‖ ≤ W.X i ^ (A₁ B : ℝ) := fun k => by
        rw [Complex.norm_exp, ← Complex.ofReal_mul, Complex.ofReal_re, Real.rpow_def_of_pos hX]
        refine Real.exp_le_exp.2 ?_
        have hb := (hν μ k).trans ((le_abs_self _).trans (log_le hM E.hW hX ((upTo_mem hM E.hW).1 hμ)))
        rw [mul_comm (Real.log _)]
        show ν μ k * σ ≤ (A₁ B : ℝ) * ArtinGalois.A9.lX W i
        calc ν μ k * σ ≤ |ν μ k| * σ := mul_le_mul_of_nonneg_right (le_abs_self _) (sigma_le W).1.le
          _ ≤ |ν μ k| * 1 := mul_le_mul_of_nonneg_left (sigma_le W).2 (abs_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact hb
      have hint : ∑ k, ‖∫ t, G t * g μ k t‖ ≤ I₀ * ‖mono (fun p : B.P => ((2 * M * nm p : ℝ) : ℂ)) μ‖ := by
        refine (Finset.sum_le_sum fun k _ => norm_integral_le_integral_norm _).trans ?_
        rw [← integral_finsetSum _ fun k _ => (hgi μ k).norm]
        refine le_trans (integral_mono (integrable_finsetSum _ fun k _ => (hgi μ k).norm)
          (hGi.norm.mul_const ‖mono (fun p : B.P => ((2 * M * nm p : ℝ) : ℂ)) μ‖) fun t => ?_) ?_
        · simp only [norm_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hgb μ t) (norm_nonneg _)
        · rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right hGb (norm_nonneg _)
      calc ∑ k, ‖f (some ⟨μ, k⟩)‖
          ≤ ∑ k, ‖∫ t, G t * g μ k t‖ * (‖MvPowerSeries.coeff μ (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) z‖ * W.X i ^ (A₁ B : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [f, Option.elim_some, norm_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp k) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ _ := by
            rw [← Finset.sum_mul, norm_mul]
            refine (mul_le_mul_of_nonneg_right hint (by positivity)).trans_eq (by ring)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
  · intro u hu
    have eG : ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u = G := funext fun t => by
      simp only [hG, ArtinGalois.A9.KernelLineWeight, ArtinGalois.A9.lυ, hu, Complex.ofReal_re]
    have ea : ∀ t, ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t = tw P Q u.im t := fun t => funext fun p => by
      rw [Pi.add_apply, shift_phi hM hB, shift_psi hM hB, hu]
      rfl
    rw [Finset.sum_insertNone, Finset.sum_sigma]
    show ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z = _
    rw [ArtinGalois.A9.CenteredKernelCutoff, Pi.sub_apply, ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV, finsum_eq_sum_of_support_subset _ (s := S) ?_, Finset.sum_apply,
      sub_eq_neg_add]
    · refine congrArg₂ _ (by simp [f, v]) (Finset.sum_congr rfl fun μ _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, eG, ea, hge, Finset.mul_sum, ← mul_assoc]
      rw [integral_finsetSum _ fun k _ => (hgi μ k).mul_const _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const]
      simp only [f, v, Option.elim_some]
      conv_rhs => rw [← Complex.re_add_im u, hu, show -((ν μ k : ℂ) * (σ + u.im * I)) =
        -((ν μ k : ℂ) * σ) + -((ν μ k : ℂ) * u.im * I) by ring, exp_add, exp_neg ((ν μ k : ℂ) * σ)]
      field_simp
    · intro μ hμ
      rw [Finset.mem_coe, hSdef, upTo_mem]
      by_contra hc
      exact hμ (by simp [hL u hu μ (not_le.1 hc)])

end ArtinGaloisProofs.A6Short
