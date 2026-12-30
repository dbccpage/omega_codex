import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.LargeMember
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

section two
variable {U V : Type}

def G2 (Ga : ℝ → Set (U → ℂ)) (Gb : ℝ → Set (V → ℂ)) (x : ℝ) : Set (U × V → ℂ) :=
  {f | ∃ x₁ x₂ f₁ f₂, f₁ ∈ Ga x₁ ∧ f₂ ∈ Gb x₂ ∧ x ≤ x₁ + x₂ ∧ f = fun t => f₁ t.1 * conj (f₂ t.2)}

variable {Ga : ℝ → Set (U → ℂ)} {Gb : ℝ → Set (V → ℂ)}

theorem G2.grd (ha : Grd Ga) (hb : Grd Gb) : Grd (G2 Ga Gb) := by
  refine ⟨⟨0, 0, 1, 1, ha.one, hb.one, by simp, funext fun t => by simp⟩, ?_⟩
  rintro x y _ _ ⟨x₁, x₂, f₁, f₂, h₁, h₂, hx, rfl⟩ ⟨y₁, y₂, g₁, g₂, k₁, k₂, hy, rfl⟩
  exact ⟨x₁ + y₁, x₂ + y₂, f₁ * g₁, f₂ * g₂, ha.mul _ _ _ _ h₁ k₁, hb.mul _ _ _ _ h₂ k₂, by linarith,
    funext fun t => by simp only [Pi.mul_apply, map_mul]; ring⟩

theorem G2.le {x y : ℝ} (h : x ≤ y) : Spn (G2 Ga Gb) y ≤ Spn (G2 Ga Gb) x :=
  Submodule.span_mono fun _ ⟨x₁, x₂, f₁, f₂, h₁, h₂, hy, e⟩ => ⟨x₁, x₂, f₁, f₂, h₁, h₂, h.trans hy, e⟩

theorem G2.fst (hb : Grd Gb) {x : ℝ} {f : U → ℂ} (hf : f ∈ Spn Ga x) :
    (fun t : U × V => f t.1) ∈ Spn (G2 Ga Gb) x := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span ⟨x, 0, f, 1, hf, hb.one, by simp, funext fun t => by simp⟩
  | zero => exact Submodule.zero_mem _
  | add f g _ _ a b => exact Submodule.add_mem _ a b
  | smul s f _ a => exact Submodule.smul_mem _ s a

theorem G2.snd (ha : Grd Ga) {x : ℝ} {f : V → ℂ} (hf : f ∈ Spn Gb x) :
    (fun t : U × V => conj (f t.2)) ∈ Spn (G2 Ga Gb) x := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span ⟨0, x, 1, f, ha.one, hf, by simp, funext fun t => by simp⟩
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  | add f g _ _ a b =>
    simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ a b
  | smul s f _ a =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (conj s) a

end two

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N : ℕ} {KD : ℝ}

theorem line_Q (E : Env W c i e₂ N KD) {h : ℕ} (hN : 2 + h * 2 ≤ N)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
    (hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a))))
    (e₄ : ℝ) {Ee Kk : ℝ} (hT : 0 < W.T i) (hTe : (W.T i ^ e₄) ^ W.ι i ≤ Ee)
    (hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧ ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk)
    {ζ : ℝ → ℂ} {C lo hi : ℝ} (hζ : TwiceDiffBoundedCut C lo hi ζ) {u : ℂ} {s : ℝ} (hu : u.re = s) :
    Integrable (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u) ∧
    (∫ t, ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t‖) ≤
      C * (hi - lo) * (Real.exp ((W.ι i - s) * lo) + Real.exp ((W.ι i - s) * hi)) * ZPartSizeBound W i KD h j * (Ee * Kk) ∧
    ∃ G0 : ArtinGalois.A9.LineParameters h → ℂ, Integrable G0 ∧
      ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u = (fun t => G0 t * exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t) p)) ∧
      ∀ y, ∀ f ∈ GradedExponentials W i h u y, Integrable (fun t => G0 t * f t) ∧
        (hi + 2 * h * (j + 2 * h) < y → ∫ t, G0 t * f t = 0) := by
  have hM := E.hM
  have hB := E.hB
  obtain ⟨hKi, hKb, hKz⟩ := kernel_factor_on_lines (W := W) (i := i) vdm η j hη E.hι
  obtain ⟨b, hbs, hb⟩ := exists_majorant_pw_and_norm_D_az_le E (by omega) hS ψ hd
  set x : ℝ := W.ι i - s with hx
  obtain ⟨hζi, hζb⟩ := hζ.line x
  set A : ℝ → ℂ := fun θ => ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * hat ζ (x + θ * I) with hA
  set Cw : ℝ → ℂ := fun w =>
    ((W.T i ^ e₄ : ℝ) : ℂ) ^ ((W.ι i : ℝ) + w * I : ℂ) * kk (W.ι i + w * I) with hC
  set Kv : (Fin h → ℝ) → ℂ := fun v => ArtinGalois.A9.kz vdm η j (zv W i v) with hKv
  have hTp : 0 < W.T i ^ e₄ := Real.rpow_pos_of_pos hT _
  have hCi : Integrable Cw := hk.1.bdd_mul
    (Continuous.aestronglyMeasurable (Continuous.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast hTp.ne')))) (c := (W.T i ^ e₄) ^ W.ι i)
    (ae_of_all _ fun w => le_of_eq (by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hTp]; simp))
  have hAi : Integrable A := hζi.const_mul _
  set G0 : ArtinGalois.A9.LineParameters h → ℂ := fun t => A t.1 * (Kv t.2.1 * Cw t.2.2) with hG0
  have hG0i : Integrable G0 := by
    rw [Measure.volume_eq_prod]
    exact hAi.mul_prod (hKi.mul_prod hCi)
  have hz : ∀ t : ArtinGalois.A9.LineParameters h, ∀ a, (ArtinGalois.A9.lz W i t a).re = 2 * W.ι i := fun t a => by simp [ArtinGalois.A9.lz]
  have eG : ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u = fun t => G0 t * exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t) p) := by
    funext t
    simp only [ArtinGalois.A9.KernelLineWeight, D_az_eq_exp_tsum, hG0, hA, hC, hKv, ArtinGalois.A9.lυ, ArtinGalois.A9.lα, hx, hu]
    simp only [show zv W i t.2.1 = ArtinGalois.A9.lz W i t from rfl]
    push_cast
    ring
  have hlm : ∀ p, Measurable fun t : ArtinGalois.A9.LineParameters h => pw W ψ (ArtinGalois.A9.lz W i t) p := fun p => by
    simp only [pw, ArtinGalois.A9.az, Finset.sum_apply]
    exact (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_sh hM hB _ (by simp only [ArtinGalois.A9.lz]; fun_prop) _)).measurable
  have hDm : Measurable fun t : ArtinGalois.A9.LineParameters h => exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t) p) := by
    have := countable_P hB
    have hs : ∀ t, Summable fun p => pw W ψ (ArtinGalois.A9.lz W i t) p := fun t =>
      Summable.of_norm_bounded hbs fun p => ((hb _ (hz t)).1 p).trans
        ((le_abs_self _).trans_eq (by simp))
    refine Complex.continuous_exp.measurable.comp (continuous_tsum (fun p => ?_) hbs fun p t =>
      ((hb _ (hz t)).1 p).trans ((le_abs_self _).trans_eq (by simp))).measurable
    simp only [pw, ArtinGalois.A9.az, Finset.sum_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_sh hM hB _ (by simp only [ArtinGalois.A9.lz]; fun_prop) _)
  have hDb : ∀ t : ArtinGalois.A9.LineParameters h, ‖exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t) p)‖ ≤ KD ^ h := fun t => by
    rw [← D_az_eq_exp_tsum]; exact (hb _ (hz t)).2
  have hGi : Integrable (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u) := by
    rw [eG]; exact hG0i.mul_bdd hDm.aestronglyMeasurable (ae_of_all _ hDb)
  refine ⟨hGi, ?_, G0, hG0i, eG, ?_⟩
  swap
  · rintro y _ ⟨d0, d, g, hd0, hyd, rfl⟩
    set e0 : ℝ → ℂ := fun θ => exp (-(((x : ℂ) + θ * I) * d0)) with he0
    set e1 : (Fin h → ℝ) → ℂ := fun v => exp (-(∑ a, zv W i v a * d a)) with he1
    set e3 : ℝ → ℂ := fun w => exp (-(((W.ι i : ℂ) + w * I) * g)) with he3
    have ee : (fun t => G0 t * el W i u d0 d g t) =
        fun t => (A t.1 * e0 t.1) * ((Kv t.2.1 * e1 t.2.1) * (Cw t.2.2 * e3 t.2.2)) := by
      funext t
      simp only [hG0, el, he0, he1, he3, ArtinGalois.A9.lυ, ArtinGalois.A9.lα, hx, hu]
      push_cast
      ring
    have i0 : Integrable fun θ => A θ * e0 θ :=
      hAi.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (c := Real.exp (-(x * d0)))
        (ae_of_all _ fun θ => le_of_eq (by simp [he0, Complex.norm_exp]))
    have i1 : Integrable fun v => Kv v * e1 v :=
      hKi.mul_bdd (Continuous.aestronglyMeasurable (by simp only [he1, zv]; fun_prop))
        (c := Real.exp (-(∑ a, 2 * W.ι i * d a)))
        (ae_of_all _ fun v => le_of_eq (by simp [he1, zv, Complex.norm_exp]))
    have i3 : Integrable fun w => Cw w * e3 w :=
      hCi.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (c := Real.exp (-(W.ι i * g)))
        (ae_of_all _ fun w => le_of_eq (by simp [he3, Complex.norm_exp]))
    rw [ee, Measure.volume_eq_prod]
    refine ⟨i0.mul_prod (i1.mul_prod i3), fun hy => ?_⟩
    rw [integral_prod_mul (fun θ => A θ * e0 θ)
      (fun q : (Fin h → ℝ) × ℝ => (Kv q.1 * e1 q.1) * (Cw q.2 * e3 q.2))]
    rcases lt_or_ge hi d0 with h0 | h0
    · simp only [hA, he0, mul_assoc]
      rw [integral_const_mul, hζ.inv, hζ.zero _ (Or.inr h0)]
      simp
    · have : ∃ a, (j : ℝ) + 2 * h < d a := by
        by_contra hh
        push Not at hh
        have : ∑ a, d a ≤ h * ((j : ℝ) + 2 * h) :=
          (Finset.sum_le_sum fun a _ => hh a).trans (by simp; linarith)
        linarith
      rw [Measure.volume_eq_prod, integral_prod_mul (fun v => Kv v * e1 v) (fun w => Cw w * e3 w),
        show ∫ v, Kv v * e1 v = 0 from hKz d this]
      simp
  have e1 : ∫ t, ‖G0 t‖ = (∫ θ, ‖A θ‖) * ((∫ v, ‖Kv v‖) * ∫ w, ‖Cw w‖) := by
    simp only [hG0, norm_mul]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun θ => ‖A θ‖)
      (fun q : (Fin h → ℝ) × ℝ => ‖Kv q.1‖ * ‖Cw q.2‖), Measure.volume_eq_prod,
      integral_prod_mul (fun v => ‖Kv v‖) (fun w => ‖Cw w‖)]
  have h2p : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hAb : ∫ θ, ‖A θ‖ ≤ ((2 * Real.pi) ^ (h + 2))⁻¹ *
      (2 * Real.pi * C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi))) := by
    simp only [hA, norm_mul, integral_const_mul]
    rw [show ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ = ((2 * Real.pi) ^ (h + 2))⁻¹ by
      simp [abs_of_pos Real.pi_pos]]
    exact mul_le_mul_of_nonneg_left hζb (by positivity)
  have hCb : ∫ w, ‖Cw w‖ ≤ Ee * Kk := by
    have e : (fun w => ‖Cw w‖) = fun w : ℝ => (W.T i ^ e₄) ^ W.ι i * ‖kk (W.ι i + w * I)‖ := by
      funext w
      rw [hC, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hTp]
      simp
    rw [e, integral_const_mul]
    exact mul_le_mul hTe hk.2 (integral_nonneg fun w => norm_nonneg _)
      ((Real.rpow_nonneg hTp.le _).trans hTe)
  calc ∫ t, ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t‖ ≤ ∫ t, KD ^ h * ‖G0 t‖ := by
        refine integral_mono hGi.norm (hG0i.norm.const_mul _) fun t => ?_
        rw [eG, norm_mul, mul_comm (KD ^ h)]
        exact mul_le_mul_of_nonneg_left (hDb t) (norm_nonneg _)
    _ ≤ KD ^ h * ((((2 * Real.pi) ^ (h + 2))⁻¹ *
        (2 * Real.pi * C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi)))) *
        ((h.factorial : ℝ) * (2 * Real.pi * (4 * h * Real.exp (2 * W.ι i * (j + 2 * h)))) ^ h * (Ee * Kk))) := by
        rw [integral_const_mul, e1]
        refine mul_le_mul_of_nonneg_left (mul_le_mul hAb (mul_le_mul hKb hCb
          (integral_nonneg fun w => norm_nonneg _) (le_trans (integral_nonneg fun v => norm_nonneg _) hKb))
          ?_ (le_trans (integral_nonneg fun v => norm_nonneg _) hAb)) (pow_nonneg (zero_le_one.trans E.one_le) _)
        exact mul_nonneg (integral_nonneg fun w => norm_nonneg _) (integral_nonneg fun w => norm_nonneg _)
    _ = (2 * Real.pi)⁻¹ * (C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi)) * ZPartSizeBound W i KD h j * (Ee * Kk)) := by
        simp only [ZPartSizeBound, mul_pow, pow_add]
        field_simp
    _ ≤ _ := by
        refine mul_le_of_le_one_left ?_ (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
        have : 0 ≤ C := hζ.nonneg
        have : 0 ≤ hi - lo := sub_nonneg.2 hζ.le
        have : 0 ≤ Ee * Kk := mul_nonneg ((Real.rpow_nonneg hTp.le _).trans hTe)
          ((integral_nonneg fun w => norm_nonneg _).trans hk.2)
        have : 0 ≤ KD := zero_le_one.trans E.one_le
        have : 0 ≤ ZPartSizeBound W i KD h j := by simp only [ZPartSizeBound]; positivity
        positivity

end ArtinGaloisProofs.LowProductMeanSteps
