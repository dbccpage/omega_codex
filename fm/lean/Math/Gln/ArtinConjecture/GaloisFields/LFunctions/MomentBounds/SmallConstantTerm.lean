import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.KernelAverage
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N : ℕ} {KD : ℝ}

theorem Fs_bound (E : Env W c i e₂ N KD) (hN : 1 ≤ N)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    {h : ℕ} {η : ℝ → ℂ} (hη : TwiceDiffBoundedCut 1 (-(h : ℝ)) h η) {d : B.P → ℂ} (hd : T1 W c i d) (J : ℝ) :
    ‖SmoothedCoefficientSum W.φ d η J‖ ≤ 4 * h * Real.exp (2 * W.ι i * (J + h)) * KD := by
  have hM := E.hM
  have hB := E.hB
  haveI := countable_P hB
  obtain ⟨b, hb0, hbs, hbb⟩ := exists_summable_majorant_sh_mul_st E hN hS hd
  obtain ⟨hi, hib⟩ := eta_line hη E.hι (k := J)
  set z : ℝ → ℂ := fun t => (2 * W.ι i : ℝ) + t * I with hz
  set f : ℝ → ℂ := fun t => hat η (z t) * exp ((J : ℂ) * z t) with hf
  have hfi : Integrable f := hi
  have hfb : ∫ t, ‖f t‖ ≤ 2 * Real.pi * (4 * h * Real.exp (2 * W.ι i * (J + h))) := hib
  set q : B.P → ℂ := fun p => W.φ p * conj (d p) with hq
  set l : ℝ → B.P → ℂ := fun t => sh q (z t) with hl
  have hlb : ∀ t p, ‖l t p‖ ≤ b p := fun t p => by
    refine le_of_eq_of_le ?_ (hbb (z t) p (by simp [hz]))
    simp only [hl, hq, sh, st, bar_bar hM hB]
    congr 1; ring
  have hls : ∀ t, Summable fun p => ‖l t p‖ := fun t =>
    hbs.of_nonneg_of_le (fun _ => norm_nonneg _) (hlb t)
  have hbs' : Summable fun p => ‖(b p : ℂ)‖ := by simpa [abs_of_nonneg (hb0 _)] using hbs
  have hexp := ((hM _ hB).2.2.2.2.2.2.2 (fun p => (b p : ℂ)) hbs').2
  have H := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun μ t => f t * (mono (l t) μ / (fact μ : ℂ)))
    (f := fun t => f t * exp (∑' p, l t p))
    (fun μ t => ‖f t‖ * (‖mono (fun p => (b p : ℂ)) μ‖ / (fact μ : ℝ)))
    (fun μ => hfi.1.mul ((measurable_mono (fun p => (continuous_sh hM hB q (by fun_prop) p).measurable)
      μ).div_const _).aestronglyMeasurable)
    (fun μ => ae_of_all _ fun t => by
      rw [norm_mul, norm_div, Complex.norm_natCast]
      gcongr
      exact norm_mono_le (hlb t) μ)
    (ae_of_all _ fun t => hexp.summable.mul_left _)
    (by simp_rw [tsum_mul_left]; exact hfi.norm.mul_const _)
    (ae_of_all _ fun t => (((hM _ hB).2.2.2.2.2.2.2 (l t) (hls t)).1).mul_left _)
  have ev : ∀ μ : B.P →₀ ℕ, ∫ t, f t * (mono (l t) μ / (fact μ : ℂ)) =
      2 * Real.pi * (mono q μ / (fact μ : ℂ) * η (Real.log (len μ) - J)) := by
    intro μ
    rw [show (fun t => f t * (mono (l t) μ / (fact μ : ℂ))) = fun t : ℝ =>
        mono q μ / (fact μ : ℂ) * (hat η ((2 * W.ι i : ℝ) + t * I) *
          exp (-(((2 * W.ι i : ℝ) + t * I) * ((Real.log (len μ) - J : ℝ) : ℂ)))) from funext fun t => by
      simp only [hf, hl, mono_sh' hM hB, hz]
      rw [show -(((2 * W.ι i : ℝ) + t * I : ℂ) * ((Real.log (len μ) - J : ℝ) : ℂ)) =
        (J : ℂ) * ((2 * W.ι i : ℝ) + t * I) + -(((2 * W.ι i : ℝ) + t * I) * (Real.log (len μ) : ℂ)) from by
          push_cast; ring, Complex.exp_add]
      ring, integral_const_mul, hη.inv]
    ring
  have hfin : (Function.support fun μ : B.P →₀ ℕ =>
      mono q μ / (fact μ : ℂ) * η (Real.log (len μ) - J)).Finite := by
    refine ((hM _ hB).2.1 (Real.exp (J + h))).2.subset fun μ hμ => ?_
    by_contra hc
    have : J + h < Real.log (len μ) := by
      rw [← Real.log_exp (J + h)]; exact Real.log_lt_log (Real.exp_pos _) (not_le.1 hc)
    exact hμ (by simp [hη.zero (Real.log (len μ) - J) (Or.inr (by linarith))])
  have e : SmoothedCoefficientSum W.φ d η J = (2 * Real.pi : ℂ)⁻¹ * ∫ t, f t * exp (∑' p, l t p) := by
    rw [← H.tsum_eq]
    simp only [ev, tsum_mul_left, SmoothedCoefficientSum]
    rw [tsum_eq_finsum hfin]
    field_simp
    rfl
  rw [e, norm_mul, show ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by simp [abs_of_pos Real.pi_pos],
    inv_mul_le_iff₀ Real.two_pi_pos]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc _ ≤ ∫ t, ‖f t‖ * KD := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) (hfi.norm.mul_const _)
          (ae_of_all _ fun t => ?_)
        dsimp only
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [show (∑' p, l t p) = pr (sh W.φ (z t)) (st d) from tsum_congr fun p => by
          simp only [hl, hq, sh, st, bar_bar hM hB]; ring]
        exact E.hD _ _ (tame_T1 E hN (Or.inl rfl)) (tame_T1 E hN (T1_st hM E.hW hd)) _
          (by simp [hz]; linarith [E.hι])
    _ ≤ _ := by
        rw [integral_mul_const]
        exact (mul_le_mul_of_nonneg_right hfb (zero_le_one.trans E.one_le)).trans_eq (by ring)

theorem norm_ss_le_Zs (E : Env W c i e₂ N KD) (hN : 1 ≤ N)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    {h : ℕ} (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
    (hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a)))) :
    ‖ss W.S vdm h ψ η j‖ ≤ ZPartSizeBound W i KD h j := by
  set Q := 4 * (h : ℝ) * Real.exp (2 * W.ι i * (j + 2 * h)) * KD with hQ
  have hQ0 : 0 ≤ Q := by have := zero_le_one.trans E.one_le; positivity
  have hb : ∀ (a : Fin h) (J : ℝ), J ≤ j + h → ‖SmoothedCoefficientSum W.φ (off W.S (dt B (ψ a))) (η a) J‖ ≤ Q := by
    intro a J hJ
    refine (Fs_bound E hN hS (hη a) (hd a) J).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (zero_le_one.trans E.one_le))
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [E.hι])
  have hZ : ZPartSizeBound W i KD h j = (h.factorial : ℝ) * Q ^ h := rfl
  rw [hZ]
  cases vdm
  · simp only [ss, Bool.false_eq_true, if_false, norm_prod]
    refine ((Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (g := fun _ => Q) fun a _ =>
      hb a j (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])).trans (by simp)).trans
      (le_mul_of_one_le_left (pow_nonneg hQ0 _) (by exact_mod_cast h.factorial_pos))
  · simp only [ss, if_true, Matrix.det_apply']
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => Q ^ h) fun σ _ => ?_).trans (by simp [Fintype.card_perm])
    rw [norm_mul, norm_prod, show ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e], one_mul]
    refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (g := fun _ => Q) fun a _ => ?_).trans (by simp)
    simp only [Matrix.of_apply]
    have : ((a : ℕ) : ℝ) ≤ h := by exact_mod_cast a.2.le
    exact hb _ _ (by linarith)

end ArtinGaloisProofs.CutoffMomentBound
