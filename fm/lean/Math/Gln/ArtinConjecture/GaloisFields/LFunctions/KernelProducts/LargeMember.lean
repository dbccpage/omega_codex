import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.TailLength
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {NB : ℕ} {R : ℝ}

def Λ (W : TowerWithFamilies B) (i : W.Fam) (h : ℕ) (j : ℤ) : ℝ := ArtinGalois.A9.lX W i / 20 + 1 + 2 * h * (j + 2 * h)

theorem lam_le (b : Big W i R) {n₀ h : ℕ} (hh' : (h : ℝ) = 40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1))
    (hlX : 2 + 4 * (h : ℝ) ^ 2 ≤ W.𝓛 i) {j : ℤ} (hj1 : ArtinGalois.A9.lX W i / 40 ≤ (n₀ + 1) * j)
    (hj2 : ((n₀ : ℝ) + 1) * j ≤ ArtinGalois.A9.lX W i / 20) :
    0 ≤ (j : ℝ) ∧ (j : ℝ) ≤ ArtinGalois.A9.lX W i / 20 ∧ 0 ≤ Λ W i h j ∧ Λ W i h j ≤ A₁ B * ArtinGalois.A9.lX W i := by
  obtain ⟨hR, hN, hι, hι1, hl, hιl, hσl, hlR, hT, hX0, hσ, hσ1, hιR, he⟩ := b.facts
  obtain ⟨ha, -, -, -, -, -, hA₁⟩ := consts B
  have hn : (1 : ℝ) ≤ (n₀ : ℝ) + 1 := by linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  have hj0 : (0 : ℝ) ≤ j := by
    by_contra hc
    nlinarith [mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < (n₀ : ℝ) + 1) (not_le.1 hc)]
  have hlX2 : 2 + 4 * (h : ℝ) ^ 2 ≤ ArtinGalois.A9.lX W i := by
    rw [he]; exact hlX.trans (le_mul_of_one_le_left (zero_le_one.trans b.one) hN)
  refine ⟨hj0, le_trans (le_mul_of_one_le_left hj0 hn) hj2, by unfold Λ; positivity, ?_⟩
  have h1 : 2 * (h : ℝ) * j ≤ 4 * (aa B + 1) * ArtinGalois.A9.lX W i := by
    calc 2 * (h : ℝ) * j = 80 * ((aa B : ℝ) + 1) * (((n₀ : ℝ) + 1) * j) := by rw [hh']; ring
      _ ≤ 80 * ((aa B : ℝ) + 1) * (ArtinGalois.A9.lX W i / 20) := mul_le_mul_of_nonneg_left hj2 (by positivity)
      _ = _ := by ring
  rw [hA₁, Λ]
  nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ ArtinGalois.A9.lX W i)]

structure Mem' (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ) (NB : ℕ) (R : ℝ) (h : ℕ) : Prop where
  env : Env W c i e₂ NB R
  hN : 2 + h * 2 + (2 + h * 2) + (2 + h * 2 + (2 + h * 2)) ≤ NB
  hS : ∀ a, ArtinGalois.A6.Tame W c i NB a →
    (Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) ∧ nsq (sh a (W.ι i / 2 : ℝ)) ≤ W.𝓛 i
  big : Big W i R
  hlX : 2 + 4 * (h : ℝ) ^ 2 ≤ W.𝓛 i

structure Choice (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (n₀ : ℕ) {h : ℕ} (ψ : Fin h → Option B.Form)
    (η : Fin h → ℝ → ℂ) (j : ℤ) : Prop where
  hh' : (h : ℝ) = 40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1)
  hj1 : ArtinGalois.A9.lX W i / 40 ≤ (n₀ + 1) * j
  hj2 : ((n₀ : ℝ) + 1) * j ≤ ArtinGalois.A9.lX W i / 20
  hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)
  hd : ∀ a, T1 W c i (off W.S (dt B (ψ a)))

variable {n₀ h : ℕ} {ψ : Fin h → Option B.Form} {η : Fin h → ℝ → ℂ} {j : ℤ}

theorem QG_eq_of_re_eq {u u' : ℂ} (hu : u.re = u'.re) (vdm : Bool) (e₄ : ℝ) (ζ : ℝ → ℂ) :
    ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u = ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u' := by
  funext t
  simp only [ArtinGalois.A9.KernelLineWeight, ArtinGalois.A9.lυ, hu]

theorem tail_member (M : Mem' W c i e₂ NB R h) (P : Choice W c i n₀ ψ η j) (vdm : Bool) (e₃ e₄ : ℝ)
    {C Kk : ℝ} (hC : ∀ a b : ℝ, 0 ≤ a + b → TwiceDiffBoundedCut C (-a) b (twoPointCutoff a b))
    (hKk : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → Integrable (fun t : ℝ => kk (σ + t * I)) ∧
      ∫ t : ℝ, ‖kk (σ + t * I)‖ ≤ Kk / σ) (hKk0 : 0 ≤ Kk) {W₀ : ℝ}
    (hWQ : C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
      (Real.exp e₄ * Kk) ≤ W₀) {u u' : ℂ} (hu : u.re = ArtinGalois.A9.σ W) (hu' : u'.re = ArtinGalois.A9.σ W) :
    Integrable (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ (ArtinGalois.A9.ηlo W i) u) ∧
    (∫ t, ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ (ArtinGalois.A9.ηlo W i) u t‖) ≤ W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ) ∧
    Integrable (KernelProductChange W i vdm ψ η j e₃ e₄ (ArtinGalois.A9.ηlo W i) u u') (volume : Measure (ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h)) ∧
    (∀ p, Measurable fun t => KernelProductChangeData W i ψ u u' t p) ∧
    (∀ t, IsShiftedTame W c i (2 + h * 2 + (2 + h * 2)) (KernelProductChangeData W i ψ u u' t)) ∧
    (∀ μ : B.P →₀ ℕ, Real.exp (2 * Λ W i h j) < len μ →
      ∫ t, KernelProductChange W i vdm ψ η j e₃ e₄ (ArtinGalois.A9.ηlo W i) u u' t * mono (KernelProductChangeData W i ψ u u' t) μ = 0) ∧
    ∫ t, ‖KernelProductChange W i vdm ψ η j e₃ e₄ (ArtinGalois.A9.ηlo W i) u u' t‖ ≤
      2 * W.T i ^ (16 * ((h : ℝ) + 1) ^ 2) * (W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ)) ^ 2 := by
  obtain ⟨E, hN, hS, b, hlX⟩ := M
  obtain ⟨hh', hj1, hj2, hη, hd⟩ := P
  obtain ⟨hR, hN1, hι, hι1, hl, hιl, hσl, hlR, hT, hX0, hσ, hσ1, hιR, he⟩ := b.facts
  obtain ⟨hj0, hjl, -, -⟩ := lam_le b hh' hlX hj1 hj2
  obtain ⟨ha, -, -, -, -, -, -⟩ := consts B
  have hTe : (W.T i ^ e₄) ^ W.ι i ≤ Real.exp e₄ := by
    rw [← Real.rpow_mul hT.le, Real.rpow_def_of_pos hT,
      show Real.log (W.T i) * (e₄ * W.ι i) = e₄ by
        rw [TowerWithFamilies.ι, TowerWithFamilies.𝓛]
        have : Real.log (W.T i) ≠ 0 := ne_of_gt (Real.log_pos (by linarith [b.T2]))
        field_simp]
  obtain ⟨hk1, hk2⟩ := hKk _ hι hι1
  have hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧ ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk * R :=
    ⟨hk1, hk2.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hιR hKk0)⟩
  have hZs : ZPartSizeBound W i R h j ≤ LargeMemberFactorialConstant W.N h * R ^ h := by
    rw [LargeMemberFactorialConstant, mul_assoc, ← mul_pow]
    unfold ZPartSizeBound
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (Nat.cast_nonneg _)
    gcongr 4 * (h : ℝ) * Real.exp ?_ * R
    nlinarith [mul_le_mul_of_nonneg_left hjl hι.le,
      mul_le_mul_of_nonneg_right hι1 (by positivity : (0 : ℝ) ≤ 2 * h)]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (((hC 0 0 (by norm_num)).bd 0).1)
  have hCz : 0 ≤ LargeMemberFactorialConstant W.N h := by unfold LargeMemberFactorialConstant; positivity
  have hZ0 : 0 ≤ ZPartSizeBound W i R h j := by unfold ZPartSizeBound; positivity
  obtain ⟨h1, h2⟩ := b.low_cutoff_bound
  have hc := hC ((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) (ArtinGalois.A9.lX W i / 20 + 1) (by positivity)
  rw [← ηlo_eq] at hc
  have hbd : C * (ArtinGalois.A9.lX W i / 20 + 1 - -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) *
      (Real.exp ((W.ι i - ArtinGalois.A9.σ W) * -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) +
        Real.exp ((W.ι i - ArtinGalois.A9.σ W) * (ArtinGalois.A9.lX W i / 20 + 1))) *
      ZPartSizeBound W i R h j * (Real.exp e₄ * (Kk * R)) ≤ W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ) := by
    calc _ ≤ C * (((2 * aa B + 4) * W.N + 2) * R) * (2 * Real.exp (W.N + 1) * W.T i ^ (1 / 20 : ℝ)) *
          (LargeMemberFactorialConstant W.N h * R ^ h) * (Real.exp e₄ * (Kk * R)) := by
          have : 0 ≤ ArtinGalois.A9.lX W i / 20 + 1 - -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) := sub_nonneg.2 hc.le
          gcongr
      _ = C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
          (Real.exp e₄ * Kk) * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hd' : 2 + h * 2 ≤ NB := le_trans (by omega) hN
  obtain ⟨q1, q2, -⟩ := line_Q E hd' (fun a ha => (hS a ha).1) vdm ψ η j hη hd e₄ hT hTe hk hc hu
  obtain ⟨t1, t2, t3, t4, t5⟩ := tail_data E hd' hS vdm ψ η j hη hd e₃ e₄ hT hTe hk hc u u' hu hu'
  refine ⟨q1, q2.trans hbd, t1, t2, t3, t4, t5.trans ?_⟩
  have hexp : ∀ x : ℝ, x ≤ 16 * ((h : ℝ) + 1) ^ 2 → Real.exp (x * W.𝓛 i) ≤ W.T i ^ (16 * ((h : ℝ) + 1) ^ 2) :=
    fun x hx => by
      rw [Real.rpow_def_of_pos hT, show Real.log (W.T i) = W.𝓛 i from rfl, mul_comm (W.𝓛 i)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx (zero_le_one.trans b.one))
  have hW0 : 0 ≤ W₀ := le_trans (by positivity) hWQ
  have hx := hexp (4 * ((h : ℝ) + 1) ^ 2) (by nlinarith)
  have hy := hexp (4 * (4 * ((h : ℝ) + 1) ^ 2)) (by nlinarith)
  rw [mul_assoc 4 (4 * ((h : ℝ) + 1) ^ 2)] at hy
  have hpos : 0 ≤ C * (ArtinGalois.A9.lX W i / 20 + 1 - -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) *
      (Real.exp ((W.ι i - ArtinGalois.A9.σ W) * -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) +
        Real.exp ((W.ι i - ArtinGalois.A9.σ W) * (ArtinGalois.A9.lX W i / 20 + 1))) *
      ZPartSizeBound W i R h j * (Real.exp e₄ * (Kk * R)) := by
    have : 0 ≤ ArtinGalois.A9.lX W i / 20 + 1 - -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) := sub_nonneg.2 hc.le
    positivity
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ hpos hbd 2) (by positivity) (by positivity)

end ArtinGaloisProofs.LowProductMeanSteps
