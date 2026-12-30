import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.CutoffSizes
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {NB M : ℕ} {R : ℝ}

def LargeMemberFactorialConstant (N h : ℕ) : ℝ := (h.factorial : ℝ) * (4 * h * Real.exp (2 * ((N : ℝ) / 20 + 2 * h))) ^ h

theorem member (E : Env W c i e₂ NB R) (h72 : IntegratedMeanBoundAt W c i e₂ NB R)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i NB a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    {C Kk : ℝ} (hC : ∀ a b : ℝ, 0 ≤ a + b → TwiceDiffBoundedCut C (-a) b (twoPointCutoff a b))
    (hKk : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → Integrable (fun t : ℝ => kk (σ + t * I)) ∧
      ∫ t : ℝ, ‖kk (σ + t * I)‖ ≤ Kk / σ) (hKk0 : 0 ≤ Kk)
    {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) (n₀ : ℕ) {h : ℕ}
    (hh' : (h : ℝ) = 40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1)) (e₄ : ℝ) {W₀ : ℝ} (hW0 : 1 ≤ W₀)
    (hWP : C * ((3 * aa B + 5) * W.N + 2) * (2 * Real.exp ((3 * aa B + 5) * W.N + 2)) ≤ W₀)
    (hWs : C * LargeMemberFactorialConstant W.N h ≤ W₀)
    (hWQ : C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
      (Real.exp e₄ * Kk) ≤ W₀)
    (hA : 2 * (A₁ B : ℝ) / ε₁ B + 1 ≤ c.A) (hM : (M : ℝ) ≤ 1 / ε₁ B)
    (hNB : 2 + h * 2 ≤ NB) (hNB' : (2 + h * 2) * (2 * M) ≤ NB)
    (b : Big W i R) (norms_le_uniformBound : (W.N : ℝ) ≤ δ₁ B * W.𝓛 i)
    (hlX : 2 + 4 * (h : ℝ) ^ 2 ≤ W.𝓛 i) (hmass : ∀ τ, 0 ≤ W.mass i τ)
    {m : ℕ} (hm : m ≤ M) {u : ℂ} (hu : u.re = ArtinGalois.A9.σ W) :
    (∀ x : ℕ, x ≤ 3 * aa B + 5 →
      ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.act W i (ArtinGalois.A9.ηP W i x) (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) u z‖ ^ (2 * m)) ≤
        2 * (2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * (h + 3)) ∧
      ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.act W i (ArtinGalois.A9.ηP W i x) (ArtinGalois.A9.V0i W c i e₂) u z‖ ^ (2 * m)) ≤
        2 * (2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * (h + 3))) ∧
    ∀ (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ),
      (ArtinGalois.A9.lX W i / 40 ≤ (n₀ + 1) * j ∧ (n₀ + 1) * j ≤ ArtinGalois.A9.lX W i / 20 ∧
        ∀ a, ψ a ∈ Y ∧ cd B (ψ a) ≤ W.T i ∧ Test h 2 1 (η a)) →
      ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ArtinGalois.A9.ηlo W i) u z‖ ^ (2 * m)) ≤
        2 * (2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * (h + 3)) * W.T i ^ ((m : ℝ) / 10) ∧
      ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ArtinGalois.A9.ηhi W i) u z‖ ^ (2 * m)) ≤
        2 * (2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * (h + 3)) * W.T i ^ (-20 * m * ε₁ B) := by
  obtain ⟨hR, hN, hι, hι1, hl, hιl, hσl, hlR, hT, hX0, hσ, hσ1, hιR, he⟩ := b.facts
  obtain ⟨ha, hd0, hd, hε0, hε1, h200, hA₁⟩ := consts B
  obtain ⟨lX, hlX'⟩ : ∃ l, l = ArtinGalois.A9.lX W i := ⟨_, rfl⟩
  rw [← hlX'] at hl hιl hσl hlR he ⊢
  have hL : 0 ≤ W.𝓛 i := zero_le_one.trans b.one
  have hlX2 : 2 + 4 * (h : ℝ) ^ 2 ≤ lX := by
    rw [he]; exact hlX.trans (le_mul_of_one_le_left hL hN)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (((hC 0 0 (by norm_num)).bd 0).1)
  have hexpX : ∀ k : ℕ, W.X i ^ k = Real.exp (k * lX) := fun k => by
    rw [Real.exp_nat_mul, hlX', ArtinGalois.A9.lX, Real.exp_log hX0]

  have hAA : 2 * (M : ℝ) * A₁ B ≤ (c.A : ℝ) - 1 := by
    refine le_trans ?_ (le_sub_iff_add_le.2 hA)
    rw [div_eq_mul_one_div (2 * (A₁ B : ℝ))]
    calc 2 * (M : ℝ) * A₁ B = 2 * (A₁ B : ℝ) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)
  have hA1 : (A₁ B : ℝ) ≤ c.A := by
    have : (A₁ B : ℝ) ≤ 2 * A₁ B / ε₁ B := by
      rw [le_div_iff₀ hε0]; nlinarith [(Nat.cast_nonneg (A₁ B) : (0 : ℝ) ≤ A₁ B)]
    linarith
  have hcA : 1 ≤ c.A := E.hW.A1.1
  have hsize : ∀ x : ℝ, 0 ≤ x → x ≤ A₁ B * lX →
      Real.exp x ^ M * Real.exp x ^ M ≤ W.X i ^ (c.A - 1) ∧ Real.exp x ≤ W.X i ^ c.A := by
    intro x hx hx'
    rw [hexpX, hexpX, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hcA]
    refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_exp.2 (hx'.trans (mul_le_mul_of_nonneg_right hA1 (by linarith)))⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hAA (by linarith : 0 ≤ lX),
      mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hpow : (W₀ : ℝ) ^ (2 * M) * R ^ (2 + 2 * M * (h + 3)) ≤
      2 * (2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * (h + 3)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : W₀ ^ (2 * M) ≤ (2 * W₀) ^ (2 * M) := pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * W₀) (2 * M)]
  refine ⟨fun x hx => ?_, fun vdm ψ η j hadm => ?_⟩
  · have hx' : (x : ℝ) ≤ 3 * aa B + 5 := by exact_mod_cast hx
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    obtain ⟨h1, h2⟩ := b.cutoff_size_bounds hx0 hx'
    rw [← hlX'] at h1 h2
    have hc := hC 1 (x * lX + 1) (by positivity)
    have hhi : (0 : ℝ) ≤ x * lX + 1 := by positivity
    obtain ⟨s1, s2⟩ := hsize (x * lX + 1) hhi (by nlinarith)
    have hb : R * (R * (C * (x * lX + 1 - -1) * (Real.exp ((W.ι i - ArtinGalois.A9.σ W) * -1) +
        Real.exp ((W.ι i - ArtinGalois.A9.σ W) * (x * lX + 1))))) ≤ W₀ * R ^ (h + 3) := by
      calc _ ≤ R * (R * (C * (((3 * aa B + 5) * W.N + 2) * R) *
            (2 * Real.exp ((3 * aa B + 5) * W.N + 2)))) := by gcongr
        _ = C * ((3 * aa B + 5) * W.N + 2) * (2 * Real.exp ((3 * aa B + 5) * W.N + 2)) * R ^ 3 := by ring
        _ ≤ _ := mul_le_mul hWP (pow_le_pow_right₀ hR (by omega)) (by positivity) (by linarith)
    obtain ⟨m1, m2⟩ := act_moment E h72 hc hhi hm (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hNB')
      (by omega) s1 s2 hu hW0 hb
    rw [ηP_eq, ← hlX']
    exact ⟨m1.trans hpow, m2.trans hpow⟩
  · obtain ⟨hj1, hj2, hall⟩ := hadm
    have hn : (1 : ℝ) ≤ (n₀ : ℝ) + 1 := by linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
    have hj0 : (0 : ℝ) ≤ j := by
      by_contra hc
      nlinarith [mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < (n₀ : ℝ) + 1) (not_le.1 hc)]
    have hjl : (j : ℝ) ≤ lX / 20 := le_trans (le_mul_of_one_le_left hj0 hn) hj2
    have hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a) := fun a => twiceDiffBoundedCut_of_test (hall a).2.2
    have hd1 : ∀ a, T1 W c i (off W.S (dt B (ψ a))) := fun a => Y_T1 E.hW hY (hall a).1 (hall a).2.1
    have hTe : (W.T i ^ e₄) ^ W.ι i ≤ Real.exp e₄ := by
      rw [← Real.rpow_mul hT.le, Real.rpow_def_of_pos hT,
        show Real.log (W.T i) * (e₄ * W.ι i) = e₄ by
          rw [TowerWithFamilies.ι, TowerWithFamilies.𝓛]
          have : Real.log (W.T i) ≠ 0 := ne_of_gt (Real.log_pos (by linarith [b.T2]))
          field_simp]
    obtain ⟨hk1, hk2⟩ := hKk _ hι hι1
    have hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧
        ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk * R :=
      ⟨hk1, hk2.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hιR hKk0)⟩
    have hZs : ZPartSizeBound W i R h j ≤ LargeMemberFactorialConstant W.N h * R ^ h := by
      rw [LargeMemberFactorialConstant, mul_assoc, ← mul_pow]
      unfold ZPartSizeBound
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (Nat.cast_nonneg _)
      gcongr 4 * (h : ℝ) * Real.exp ?_ * R
      nlinarith [mul_le_mul_of_nonneg_left hjl hι.le,
        mul_le_mul_of_nonneg_right hι1 (by positivity : (0 : ℝ) ≤ 2 * h)]
    have hZ0 : 0 ≤ ZPartSizeBound W i R h j := by unfold ZPartSizeBound; positivity
    have hCz : 0 ≤ LargeMemberFactorialConstant W.N h := by unfold LargeMemberFactorialConstant; positivity
    have hz : ∀ Z : ℝ, 0 ≤ Z → ∀ d S : ℝ, 0 ≤ d → 0 ≤ S → d ≤ ((2 * aa B + 4) * W.N + 2) * R →
        S ≤ 2 * Real.exp (W.N + 1) * Z →
        R * (C * d * S * ZPartSizeBound W i R h j * (Real.exp e₄ * (Kk * R))) ≤ W₀ * R ^ (h + 3) * Z := by
      intro Z hZ d S hd' hS' h1 h2
      calc _ ≤ R * (C * (((2 * aa B + 4) * W.N + 2) * R) * (2 * Real.exp (W.N + 1) * Z) *
            (LargeMemberFactorialConstant W.N h * R ^ h) * (Real.exp e₄ * (Kk * R))) := by gcongr
        _ = C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
            (Real.exp e₄ * Kk) * R ^ (h + 3) * Z := by ring
        _ ≤ _ := by gcongr
    have hh2 : 2 * (h : ℝ) * (j + 2 * h) ≤ 4 * (aa B + 1) * lX + 4 * (h : ℝ) ^ 2 := by
      have e := hh'
      have : 2 * (h : ℝ) * j ≤ 4 * (aa B + 1) * lX := by
        calc 2 * (h : ℝ) * j = 80 * ((aa B : ℝ) + 1) * (((n₀ : ℝ) + 1) * j) := by rw [e]; ring
          _ ≤ 80 * ((aa B : ℝ) + 1) * (lX / 20) := mul_le_mul_of_nonneg_left hj2 (by positivity)
          _ = _ := by ring
      linarith
    have hpart : ∀ (lo hi Z : ℝ) (ζ : ℝ → ℂ), TwiceDiffBoundedCut C lo hi ζ → 0 ≤ hi → hi ≤ aa B * lX + 2 → 0 ≤ Z →
        hi - lo ≤ ((2 * aa B + 4) * W.N + 2) * R →
        Real.exp ((W.ι i - ArtinGalois.A9.σ W) * lo) + Real.exp ((W.ι i - ArtinGalois.A9.σ W) * hi) ≤
          2 * Real.exp (W.N + 1) * Z →
        (ζ 0 = 0 ∨ 1 ≤ Z) →
        ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z‖ ^ (2 * m)) ≤
          2 * (2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * (h + 3)) * Z ^ (2 * m) := by
      intro lo hi Z ζ hζ hhi hhi' hZ h1 h2 h3
      obtain ⟨s1, s2⟩ := hsize (hi + 2 * h * (j + 2 * h)) (by positivity) (by
        rw [hA₁, show (5 * (aa B : ℝ) + 5) * lX = aa B * lX + 4 * (aa B + 1) * lX + lX by ring]
        linarith only [hhi', hh2, hlX2])
      refine Qc_moment E h72 hNB hS vdm ψ η j hη hd1 hj0 e₄ hT hTe hk hζ hhi hm hNB' s1 s2 hu hW0 hZ hmass
        ?_ (hz Z hZ _ _ (sub_nonneg.2 hζ.le) (by positivity) h1 h2)
      rcases h3 with h3 | h3
      · rw [h3, norm_zero, zero_mul]; positivity
      · calc ‖ζ 0‖ * ZPartSizeBound W i R h j ≤ C * (LargeMemberFactorialConstant W.N h * R ^ h) := mul_le_mul (hζ.bd 0).1 hZs hZ0 hC0
          _ = C * LargeMemberFactorialConstant W.N h * R ^ h * 1 := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul hWs (pow_le_pow_right₀ hR (by omega)) (by positivity) (by linarith))
              h3 zero_le_one (by positivity)
    constructor
    · obtain ⟨h1, h2⟩ := b.low_cutoff_bound
      rw [← hlX'] at h1 h2
      have := hpart (-((2 * aa B + 3) * lX + 1)) (lX / 20 + 1) (W.T i ^ (1 / 20 : ℝ)) _
        (hC _ _ (by positivity)) (by positivity) (by
          linarith only [hl, mul_le_mul_of_nonneg_right ha (by linarith only [hl] : 0 ≤ lX)]) (by positivity) h1 h2
        (Or.inr (Real.one_le_rpow (by linarith [b.T2]) (by norm_num)))
      rw [ηlo_eq, ← hlX']
      refine this.trans_eq ?_
      rw [← Real.rpow_natCast (W.T i ^ (1 / 20 : ℝ)), ← Real.rpow_mul hT.le]
      push_cast; ring_nf
    · obtain ⟨h1, h2⟩ := b.high_cutoff_bound norms_le_uniformBound
      rw [← hlX'] at h1 h2
      have hlh : lX / 20 ≤ aa B * lX + 2 := by
        linarith only [hl, mul_le_mul_of_nonneg_right ha (by linarith only [hl] : 0 ≤ lX)]
      have hc := hC (-(lX / 20)) (aa B * lX + 2) (by linarith)
      rw [neg_neg] at hc
      have := hpart (lX / 20) (aa B * lX + 2) (W.T i ^ (-10 * ε₁ B)) _ hc (by positivity) le_rfl
        (by positivity) h1 h2 (Or.inl (hc.zero 0 (Or.inl (by positivity))))
      rw [ηhi_eq, ← hlX']
      refine this.trans_eq ?_
      rw [← Real.rpow_natCast (W.T i ^ (-10 * ε₁ B)), ← Real.rpow_mul hT.le]
      push_cast; ring_nf

end ArtinGaloisProofs.CutoffMomentBound
