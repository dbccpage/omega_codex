import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.KernelPieces
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N : ℕ} {KD Y : ℝ}

def zv (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (v : Fin h → ℝ) : Fin h → ℂ :=
  fun a => (2 * W.ι i : ℝ) + v a * I

def el (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (u : ℂ) (d0 : ℝ) (d : Fin h → ℝ) (g : ℝ) (t : ArtinGalois.A9.LineParameters h) : ℂ :=
  exp (-(ArtinGalois.A9.lυ W i u t * d0)) * exp (-(∑ a, zv W i t.2.1 a * d a)) * exp (-(ArtinGalois.A9.lα W i t * g))

def GradedExponentials (W : TowerWithFamilies B) (i : W.Fam) (h : ℕ) (u : ℂ) (x : ℝ) : Set (ArtinGalois.A9.LineParameters h → ℂ) :=
  {f | ∃ d0 d g, (∀ a, 0 ≤ d a) ∧ x ≤ d0 + 2 * ∑ a, d a ∧ f = el W i u d0 d g}

theorem GradedExponentials.grd (h : ℕ) (u : ℂ) : Grd (GradedExponentials W i h u) := by
  refine ⟨⟨0, 0, 0, fun _ => le_rfl, by simp, funext fun t => by simp [el]⟩, ?_⟩
  rintro x y _ _ ⟨a0, a, a2, ha, hx, rfl⟩ ⟨b0, b, b2, hb, hy, rfl⟩
  refine ⟨a0 + b0, a + b, a2 + b2, fun k => add_nonneg (ha k) (hb k), ?_, funext fun t => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib]; linarith
  · simp only [Pi.mul_apply, el, ← Complex.exp_add, Pi.add_apply]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    ring_nf

theorem el_mem_span_gradedExponentials {h : ℕ} {u : ℂ} {x d0 g : ℝ} {d : Fin h → ℝ} (hd : ∀ a, 0 ≤ d a)
    (hx : x ≤ d0 + 2 * ∑ a, d a) : el W i u d0 d g ∈ Spn (GradedExponentials W i h u) x :=
  Submodule.subset_span ⟨d0, d, g, hd, hx, rfl⟩

variable {h : ℕ} (ψ : Fin h → Option B.Form)

theorem theta_mem (E : Env W c i e₂ N KD) (u : ℂ) (p : B.P) :
    (fun t => ArtinGalois.A9.Θφ W i u t p + ArtinGalois.A9.Θψ W i ψ u t p) ∈ Spn (GradedExponentials W i h u) (Real.log (nm p)) ∧
      (fun t : ArtinGalois.A9.LineParameters h => pw W ψ (ArtinGalois.A9.lz W i t) p) ∈ Spn (GradedExponentials W i h u) 0 := by
  set l := Real.log (nm p) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by
    have := two_le_placeNorm₂ E.hM E.hB p; exact_mod_cast (by omega : 1 ≤ nm p))
  set dd : Fin h → Fin h → ℝ := fun a => Pi.single a l with hdd
  have hdd0 : ∀ a b, 0 ≤ dd a b := fun a b => by
    simp only [hdd, Pi.single_apply]; split_ifs <;> linarith
  have hds : ∀ a, ∑ b, dd a b = l := fun a => by simp [hdd]
  have hz : ∀ (a : Fin h) (v : Fin h → ℝ), ∑ b, zv W i v b * (dd a b : ℂ) = zv W i v a * l := by
    intro a v
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hdd, hb]) (by simp)]
    simp [hdd]
  constructor
  · have e : (fun t => ArtinGalois.A9.Θφ W i u t p + ArtinGalois.A9.Θψ W i ψ u t p) =
        (W.φ p * exp (-(u * l))) • (el W i u l 0 0 - el W i u l 0 l) +
        ∑ a, (st (off W.S (dt B (ψ a))) p * exp (u * l)) •
          (el W i u (-l) (dd a) 0 - el W i u (-l) (dd a) l) := by
      funext t
      simp only [ArtinGalois.A9.Θφ, ArtinGalois.A9.Θψ, ArtinGalois.A9.az, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, sh,
        Finset.sum_apply, cpow_exp E.hM E.hB, el, hz, ← hl, smul_eq_mul]
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)
      · simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, Pi.zero_apply,
          Finset.sum_const_zero, mul_one, neg_add, add_mul, Complex.exp_add]
        ring
      · simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
          Complex.ofReal_neg, neg_neg, mul_neg, neg_mul, add_mul, Complex.exp_add]
        simp only [ArtinGalois.A9.lz, zv]
        ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_))
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_))
    all_goals first
      | exact el_mem_span_gradedExponentials (fun _ => le_rfl) (by simp)
      | exact el_mem_span_gradedExponentials (hdd0 a) (by rw [hds]; linarith)
  · have e : (fun t : ArtinGalois.A9.LineParameters h => pw W ψ (ArtinGalois.A9.lz W i t) p) =
        ∑ a, (W.φ p * st (off W.S (dt B (ψ a))) (bar p)) • el W i u 0 (dd a) 0 := by
      funext t
      simp only [pw, ArtinGalois.A9.az, Finset.sum_apply, Finset.mul_sum, sh, placeNorm_bar₃ E.hM E.hB,
        cpow_exp E.hM E.hB, el, hz, ← hl, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero,
        neg_zero, Complex.exp_zero, mul_one, one_mul]
      exact Finset.sum_congr rfl fun a _ => by simp only [ArtinGalois.A9.lz, zv]; ring
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (el_mem_span_gradedExponentials (hdd0 a) (by rw [hds]; linarith))

theorem isShiftedTame_theta_add (E : Env W c i e₂ N KD) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a)))) (u : ℂ)
    (t : ArtinGalois.A9.LineParameters h) :
    IsShiftedTame W c i (2 + h * 2) (ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) := by
  have hM := E.hM
  have hB := E.hB
  have hW := E.hW
  refine isShiftedTame_add ?_ ?_
  · simp only [ArtinGalois.A9.Θφ, sh_sh hM hB, sub_eq_add_neg]
    exact isShiftedTame_add (isShiftedTame_one_shift hM hW (Or.inl rfl) (by simp [ArtinGalois.A9.lυ]))
      (isShiftedTame_neg (isShiftedTame_one_shift hM hW (Or.inl rfl) (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lα]; linarith [E.hι])))
  · have e : ArtinGalois.A9.Θψ W i ψ u t = ∑ a,
        (sh (st (off W.S (dt B (ψ a)))) (ArtinGalois.A9.lz W i t a - (u + ArtinGalois.A9.lυ W i u t)) +
        -sh (st (off W.S (dt B (ψ a)))) (ArtinGalois.A9.lz W i t a - (u + ArtinGalois.A9.lυ W i u t) + ArtinGalois.A9.lα W i t)) := by
      funext p
      simp only [ArtinGalois.A9.Θψ, ArtinGalois.A9.az, Pi.sub_apply, sh, Finset.sum_apply, Pi.add_apply, Pi.neg_apply,
        Finset.sum_mul, ← Finset.sum_sub_distrib, cpow_exp hM hB]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [sub_mul, add_mul, neg_add, neg_sub, neg_neg, neg_mul, Complex.exp_add, Complex.exp_sub,
        Complex.exp_neg]
      ring
    rw [e]
    exact isShiftedTame_sum _ fun a => isShiftedTame_add
      (isShiftedTame_one_shift hM hW (T1_st hM hW (hd a)) (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lz]; linarith))
      (isShiftedTame_neg (isShiftedTame_one_shift hM hW (T1_st hM hW (hd a))
        (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lz, ArtinGalois.A9.lα]; linarith [E.hι])))

theorem kernel_factor_on_lines (vdm : Bool) (η : Fin h → ℝ → ℂ) (j : ℤ) (hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a))
    (hι : 0 ≤ W.ι i) :
    let Kz : (Fin h → ℝ) → ℂ := fun v => ArtinGalois.A9.kz vdm η j (zv W i v)
    Integrable Kz ∧
      ∫ v, ‖Kz v‖ ≤ (h.factorial : ℝ) * (2 * Real.pi * (4 * h * Real.exp (2 * W.ι i * (j + 2 * h)))) ^ h ∧
      ∀ d : Fin h → ℝ, (∃ a, (j : ℝ) + 2 * h < d a) →
        ∫ v, Kz v * exp (-(∑ a, zv W i v a * d a)) = 0 := by
  intro Kz
  obtain ⟨s, k, hk, hs, he⟩ := exists_kz_eq_sum_prod_exp vdm η j
  obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin h) → Fin h → ℝ → ℂ, f = fun σ a (t : ℝ) =>
    hat (η a) ((2 * W.ι i : ℝ) + t * I) * exp ((((j : ℝ) + k σ a : ℝ) : ℂ) * ((2 * W.ι i : ℝ) + t * I)) :=
    ⟨_, rfl⟩
  have hl : ∀ σ a, Integrable (f σ a) ∧
      ∫ t, ‖f σ a t‖ ≤ 2 * Real.pi * (4 * h * Real.exp (2 * W.ι i * (j + 2 * h))) := by
    intro σ a
    obtain ⟨h1, h2⟩ := eta_line (hη a) (k := (j : ℝ) + k σ a) hι
    simp only [hf]
    refine ⟨h1, h2.trans ?_⟩
    have : (k σ a : ℝ) ≤ h := by exact_mod_cast hk σ a
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hi : ∀ σ, Integrable fun v : Fin h → ℝ => s σ * ∏ a, f σ a (v a) := fun σ =>
    (Integrable.fintype_prod (f := f σ) fun a => (hl σ a).1).const_mul _
  have eK : Kz = fun v => ∑ σ, s σ * ∏ a, f σ a (v a) := funext fun v => by rw [hf]; exact he _
  refine ⟨by rw [eK]; exact integrable_finsetSum _ fun σ _ => hi σ, ?_, ?_⟩
  · rw [eK]
    calc _ ≤ ∫ v : Fin h → ℝ, ∑ σ, ‖s σ * ∏ a, f σ a (v a)‖ := by
          have i1 : Integrable fun v : Fin h → ℝ => ‖∑ σ, s σ * ∏ a, f σ a (v a)‖ :=
            (integrable_finsetSum _ fun σ _ => hi σ).norm
          have i2 : Integrable fun v : Fin h → ℝ => ∑ σ, ‖s σ * ∏ a, f σ a (v a)‖ :=
            integrable_finsetSum _ fun σ _ => (hi σ).norm
          exact integral_mono i1 i2 fun v => norm_sum_le _ _
      _ = ∑ σ, ‖s σ‖ * ∏ a, ∫ t, ‖f σ a t‖ := by
          rw [integral_finsetSum _ fun σ _ => (hi σ).norm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [norm_mul, norm_prod]
          rw [integral_const_mul]
          exact congrArg _ (integral_fintype_prod_volume_eq_prod (ι := Fin h) (E := fun _ => ℝ)
            (fun a t => ‖f σ a t‖))
      _ ≤ ∑ _σ : Equiv.Perm (Fin h),
          1 * (2 * Real.pi * (4 * h * Real.exp (2 * W.ι i * (j + 2 * h)))) ^ h := by
          refine Finset.sum_le_sum fun σ _ => mul_le_mul (hs σ) ?_
            (Finset.prod_nonneg fun a _ => integral_nonneg fun t => norm_nonneg _) zero_le_one
          exact (Finset.prod_le_prod₀ (fun a _ => integral_nonneg fun t => norm_nonneg _)
            fun a _ => (hl σ a).2).trans (by simp)
      _ = _ := by simp [Fintype.card_perm]
  · rintro d ⟨a₀, ha₀⟩
    have e1 : ∀ σ v, s σ * (∏ a, f σ a (v a)) * exp (-(∑ a, zv W i v a * d a)) =
        s σ * ∏ a, f σ a (v a) * exp (-(zv W i v a * d a)) := fun σ v => by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_neg_distrib]; ring
    have e2 : ∀ (a : Fin h) (t : ℝ), ‖exp (-(((2 * W.ι i : ℝ) + t * I) * d a))‖ =
        Real.exp (-(2 * W.ι i * d a)) := fun a t => by simp [Complex.norm_exp]
    have hi2 : ∀ σ, Integrable fun v : Fin h → ℝ => s σ * ∏ a, f σ a (v a) * exp (-(zv W i v a * d a)) :=
      fun σ => (Integrable.fintype_prod
        (f := fun a t => f σ a t * exp (-(((2 * W.ι i : ℝ) + t * I) * d a)))
        fun a => (hl σ a).1.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun t => (e2 a t).le)).const_mul _
    simp only [eK, Finset.sum_mul, e1]
    rw [integral_finsetSum _ fun σ _ => hi2 σ]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [integral_const_mul]
    have := integral_fintype_prod_volume_eq_prod
      (fun a t => f σ a t * exp (-(((2 * W.ι i : ℝ) + t * I) * d a)))
    simp only [zv]
    rw [this, Finset.prod_eq_zero (Finset.mem_univ a₀), mul_zero]
    have hk' : (k σ a₀ : ℝ) ≤ h := by exact_mod_cast hk σ a₀
    rw [show (fun t => f σ a₀ t * exp (-(((2 * W.ι i : ℝ) + t * I) * d a₀))) = fun t : ℝ =>
        hat (η a₀) ((2 * W.ι i : ℝ) + t * I) *
          exp (-(((2 * W.ι i : ℝ) + t * I) * ((d a₀ - ((j : ℝ) + k σ a₀) : ℝ) : ℂ))) from funext fun t => by
      simp only [hf, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf,
      (hη a₀).inv, (hη a₀).zero _ (Or.inr (by linarith)), mul_zero]

end ArtinGaloisProofs.CutoffMomentBound
