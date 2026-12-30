import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.TestPolynomial
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

lemma rpow_pow_eq_rpow_mul {T : ℝ} (hT : 0 ≤ T) (x : ℝ) (n : ℕ) : (T ^ x) ^ n = T ^ (x * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]

lemma compactMean_zero_eq_integral {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (f : W.K → ℂ) : W.placewiseMean i f 0 = ∫ g, f g ∂W.μK := by
  have h : (fun t => W.meanTr i f t 0) = fun _ => ∫ g, f g ∂W.μK := by
    funext t
    simp [TowerWithFamilies.meanTr, TowerWithFamilies.NormalizedExponentialFunction, part, pr]
  rw [TowerWithFamilies.placewiseMean, h]
  exact tendsto_const_nhds.limUnder_eq

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Fixed (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (Y : Set (Option B.Form)) (M M1 Kb K3 Ks Kβ C1 KG Kη e₂ : ℝ)
    (G : ℂ → ℂ) : Prop where
  hm : ArtinGalois.MeanValueSeriesProperties.Mono
  hpo : ArtinGalois.MeanValueSeriesProperties.Poly
  hmean : ArtinGalois.MeanValueSeriesProperties.Mean
  ax : W.Ax c
  ϑ : 0 < c.ϑ
  ϑ1 : c.ϑ ≤ 1
  hY : IsFormClass₂ B c.R Y
  T2 : 2 ≤ W.T i
  L0 : 0 < W.𝓛 i
  ιy : W.ι i ≤ c.ϑ / 20
  ι1 : W.ι i ≤ 1
  good : ∀ a, Tame W c i 1 a → IsBoundedSquareSummableDatum c.ϑ M (W.𝓛 i) (W.ι i / 2) a
  Kb0 : 0 ≤ Kb
  l32 : ∀ F : W.K → ℂ, ∀ l, 1 ≤ l → F ∈ W.LenK i l → ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ M1 * (nm p : ℝ) ^ (-c.ϑ / 2)) → ∀ x ≥ (0 : ℝ),
    Summable (fun p => ‖sh a x p‖ ^ 2) → ‖W.placewiseMean i F a‖ ≤ Kb * W.integralLpNorm 2 F * l ^ x * Real.exp (nsq (sh a x) / 2)
  K30 : 0 ≤ K3
  triv : ∀ (a : B.P → ℂ) (Z : ℝ) (s : Finset (B.P →₀ ℕ)), 1 ≤ Z → (∀ p, ‖a p‖ ≤ M1 ^ 2) →
    (∀ μ ∈ s, (len μ : ℝ) ≤ Z) → ∑ μ ∈ s, ‖mono a μ‖ / fact μ ≤ K3 * Z ^ (2 : ℝ)
  Ks1 : 1 ≤ Ks
  sup : ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ g, ‖f g‖ ≤ Ks * l * W.integralLpNorm 2 f
  Kβ1 : 1 ≤ Kβ
  C10 : 0 ≤ C1
  bias : ∀ u : ℂ, 0 ≤ u.re → bias W c i e₂ (sh (part 0 (W.X i ^ c.A) W.φ) u) ∈ W.Len i (Kβ * W.T i ^ e₂) ∧
    W.nrm i 2 (bias W c i e₂ (sh (part 0 (W.X i ^ c.A) W.φ) u)) ≤ Kβ * W.T i ^ C1
  Gd : Differentiable ℂ G
  QuotientFormula : ∀ α : ℂ, 0 < α.re → kk α = G α / α
  StripBound₃ : ∀ α : ℂ, |α.re| ≤ c.ϑ → ‖G α‖ ≤ KG * w1 α.im
  Kη0 : 0 ≤ Kη
  eta : ∀ x t : ℝ, |x| ≤ W.ι i + σ W → ‖hat (ηlo W i) ((x : ℂ) + t * I)‖ ≤
    Kη * Real.exp ((W.ι i + σ W) * ((2 * aa B + 4) * (W.N * W.𝓛 i) + 2)) * ((2 * aa B + 4) * (W.N * W.𝓛 i) + 2) * w1 t

def BracketExponent (B : Base) (c : Consts) (h : ℕ) (e₂ e₃ e₄ C1 : ℝ) : ℝ :=
  2 * (δ₁ B * (2 * aa B + 4) + 1) + (2 * h + (e₄ * -(c.ϑ / 20) + e₄ * -(c.ϑ / 20))) + 8 * e₃ +
    (Fintype.card (ThetaPartIndex h ⊕ ThetaPartIndex h) : ℝ) ^ 2 / 2 + (e₃ * 4 + e₂ * (4 * c.A : ℕ)) + (e₂ + C1) * (4 * c.A : ℕ)

def Cst (B : Base) (c : Consts) (N h : ℕ) (s Kb K3 Ks Kβ KG Kη : ℝ) : ℝ :=
  (Kη * Real.exp ((2 * aa B + 4) * N + 2 + 2 * s) * ((2 * aa B + 4) * N + 2)) ^ 2 *
    (((h.factorial : ℝ) * (4 * h) ^ h * Real.exp ((2 * h + N) * (2 * h))) ^ 2 * |KG * KG * ((c.ϑ / 20)⁻¹ * (c.ϑ / 20)⁻¹)| *
      ((81 * 81 * K3 ^ 4 + 3) * Kb * Kβ ^ (4 * c.A) * (Ks * Kβ * Kβ) ^ (4 * c.A)) * ∫ s : K2 h → ℝ, wP s) * (∫ t, w1 t) ^ 2

variable {Y : Set (Option B.Form)} {M M1 Kb K3 Ks Kβ C1 KG Kη e₂ e₃ e₄ : ℝ} {G : ℂ → ℂ}

lemma bracketBound_le_rpow {h : ℕ} {T L : ℝ} (hT1 : 1 ≤ T) (hL : ∀ r : ℝ, Real.exp (r * L) = T ^ r) (hϑ : c.ϑ ≤ 1)
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (hKb : 0 ≤ Kb) (hK3 : 0 ≤ K3) (hKs : 1 ≤ Ks) (hKβ : 1 ≤ Kβ) :
    BBd h c L ((T ^ e₃) ^ 4 * (Kβ * T ^ e₂) ^ (4 * c.A)) ((Ks * (Kβ * T ^ e₂) * (Kβ * T ^ C1)) ^ (4 * c.A)) Kb K3 (T ^ e₃) ≤
      (81 * 81 * K3 ^ 4 + 3) * Kb * Kβ ^ (4 * c.A) * (Ks * Kβ * Kβ) ^ (4 * c.A) * T ^ (8 * e₃ +
        (Fintype.card (ThetaPartIndex h ⊕ ThetaPartIndex h) : ℝ) ^ 2 / 2 + ((e₃ * 4 + e₂ * (4 * c.A : ℕ)) + (e₂ + C1) * (4 * c.A : ℕ))) := by
  have hT0 : 0 < T := by linarith
  have hl1 : 1 ≤ (T ^ e₃) ^ 4 * (Kβ * T ^ e₂) ^ (4 * c.A) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Real.one_le_rpow hT1 he₃))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hKβ (Real.one_le_rpow hT1 he₂)))
  have hl : ((T ^ e₃) ^ 4 * (Kβ * T ^ e₂) ^ (4 * c.A)) ^ (c.ϑ / 10) ≤ (T ^ e₃) ^ 4 * (Kβ * T ^ e₂) ^ (4 * c.A) :=
    (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith : c.ϑ / 10 ≤ 1)).trans (le_of_eq (Real.rpow_one _))
  have hn : NBd K3 (T ^ e₃) ^ 4 + 3 ≤ (81 * 81 * K3 ^ 4 + 3) * T ^ (8 * e₃) := by
    have h1 : 1 ≤ T ^ (8 * e₃) := Real.one_le_rpow hT1 (by positivity)
    have : NBd K3 (T ^ e₃) ^ 4 = 81 * 81 * K3 ^ 4 * T ^ (8 * e₃) := by
      rw [NBd, show (8 : ℝ) * e₃ = e₃ * (8 : ℕ) by push_cast; ring, ← rpow_pow_eq_rpow_mul hT0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [this, add_mul]; linarith
  have hex : Real.exp ((Fintype.card (ThetaPartIndex h ⊕ ThetaPartIndex h) : ℝ) ^ 2 * L / 2) = T ^ ((Fintype.card (ThetaPartIndex h ⊕ ThetaPartIndex h) : ℝ) ^ 2 / 2) := by
    rw [← hL]; congr 1; ring
  rw [BBd, MBd, hex]
  generalize (Fintype.card (ThetaPartIndex h ⊕ ThetaPartIndex h) : ℝ) ^ 2 / 2 = Q
  generalize hn' : 4 * c.A = n at *
  have hQ : 0 ≤ T ^ Q := Real.rpow_nonneg hT0.le _
  have hS0 : 0 ≤ Kb * (Ks * (Kβ * T ^ e₂) * (Kβ * T ^ C1)) ^ n := by positivity
  calc _ ≤ (81 * 81 * K3 ^ 4 + 3) * T ^ (8 * e₃) *
        (Kb * (Ks * (Kβ * T ^ e₂) * (Kβ * T ^ C1)) ^ n * ((T ^ e₃) ^ 4 * (Kβ * T ^ e₂) ^ n) * T ^ Q) :=
        mul_le_mul hn (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hS0) hQ)
          (mul_nonneg (mul_nonneg hS0 (Real.rpow_nonneg (zero_le_one.trans hl1) _)) hQ) (by positivity)
    _ = _ := by
      simp only [mul_pow, rpow_pow_eq_rpow_mul hT0.le, Real.rpow_add hT0, add_mul]
      push_cast
      ring

lemma fin_le {p P pT g g' b Bc bT w E : ℝ} (hp : p ≤ P * pT) (hg : g ≤ g') (hb : b ≤ Bc * bT) (hw : 0 ≤ w) (hp0 : 0 ≤ p)
    (hg0 : 0 ≤ g') (hb0 : 0 ≤ b) (hE : pT * bT = E) : p * g * b * w ≤ P * g' * Bc * w * E := by
  subst hE
  calc p * g * b * w ≤ (P * pT) * g' * (Bc * bT) * w := by
        refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hp0) hb0) ?_) hw
        exact mul_le_mul (mul_le_mul_of_nonneg_right hp hg0) hb hb0 (mul_nonneg (hp0.trans hp) hg0)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem term_bd (x : Fixed W c i Y M M1 Kb K3 Ks Kβ C1 KG Kη e₂ G) {h : ℕ} (hM1 : 2 * (Fintype.card (ThetaPartIndex h) : ℝ) * M ≤ M1)
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (hj0 : 0 ≤ j)
    (hjN : (j : ℝ) ≤ W.N * W.𝓛 i) (hψ : ∀ a, ψ a ∈ Y ∧ cd B (ψ a) ≤ W.T i) (hη : ∀ a, ContDiff ℝ 2 (η a) ∧
      tsupport (η a) ⊆ Icc (-(h : ℝ)) h ∧ ∀ k ≤ 2, ∀ ν, ‖iteratedDeriv k (η a) ν‖ ≤ 1)
    (u u' : ℂ) (hu : u.re = σ W) (hu' : u'.re = σ W) (g : W.Pt i → ℂ) (o₀ : W.Ω i)
    (hpt : ∀ f : W.Pt i → ℂ, (∀ p, W.nrm i p f = W.integralLpNorm p fun g => f (o₀, g)) ∧
      (∀ l, f ∈ W.Len i l ↔ (fun g => f (o₀, g)) ∈ W.LenK i l) ∧ (∀ a, W.mean i f a = W.placewiseMean i (fun g => f (o₀, g)) a))
    (hg : g ∈ W.Len i ((W.T i ^ e₃) ^ 4)) (hgn : W.nrm i 2 g ≤ 1) {k k' : ℕ} (hk : k + k' ≤ 4 * c.A)
    (hint : Integrable (ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j 0 e₂ e₃ e₄ u u' g 0 k k')) :
    ‖∫ t, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j 0 e₂ e₃ e₄ u u' g 0 k k' t‖ ≤
      Cst B c W.N h (σ W) Kb K3 Ks Kβ KG Kη * W.T i ^ BracketExponent B c h e₂ e₃ e₄ C1 := by
  have hT1 : 1 ≤ W.T i := by linarith [x.T2]
  have hT0 : 0 < W.T i := by linarith
  have hN : (0 : ℝ) < W.N := by exact_mod_cast (show 0 < W.N by simp [TowerWithFamilies.N])
  have hδ : 0 < δ₁ B := by
    have : (0 : ℝ) < A₁ B := by exact_mod_cast (show 0 < A₁ B by simp [A₁])
    unfold δ₁; positivity
  have hs0 : 0 ≤ σ W := div_nonneg hδ.le hN.le
  have hι : 0 < W.ι i := one_div_pos.2 x.L0
  have hιL : W.ι i * W.𝓛 i = 1 := one_div_mul_cancel x.L0.ne'
  have hexp : ∀ r : ℝ, Real.exp (r * W.𝓛 i) = W.T i ^ r := fun r => by
    rw [Real.rpow_def_of_pos hT0, mul_comm, TowerWithFamilies.𝓛]
  set T := W.T i with hTdef
  set lg : ℝ := (T ^ e₃) ^ 4 with hlgdef
  set lb : ℝ := Kβ * T ^ e₂ with hlbdef
  set S : ℝ := Ks * lb * (Kβ * T ^ C1) with hSdef
  have hlg : 1 ≤ lg := one_le_pow₀ (Real.one_le_rpow hT1 he₃)
  have hlb : 1 ≤ lb := one_le_mul_of_one_le_of_one_le x.Kβ1 (Real.one_le_rpow hT1 he₂)
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le x.Ks1 hlb)
    (one_le_mul_of_one_le_of_one_le x.Kβ1 (Real.one_le_rpow hT1 x.C10))
  set AC : ℝ := (2 * aa B + 4 : ℝ) with hAC
  have hAC0 : 0 ≤ AC := by positivity
  set Hk : ℝ := Kη * Real.exp (AC * W.N + 2 + 2 * σ W) * (AC * W.N + 2) * T ^ (δ₁ B * AC + 1) with hHkdef
  have hHk0 : 0 ≤ Hk := by have := x.Kη0; positivity
  have hhat : ∀ (v : ℂ), v.re = σ W → ∀ t : LineParameters h, ‖hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i 0 v t)‖ ≤ Hk * w1 t.1 := by
    intro v hv t
    refine (x.eta (0 + W.ι i - v.re) t.1 (by rw [hv, zero_add, abs_le]; constructor <;> linarith)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (w1_nonneg _)
    have e1 : (W.ι i + σ W) * (AC * (W.N * W.𝓛 i) + 2) ≤ (AC * W.N + 2 + 2 * σ W) + δ₁ B * AC * W.𝓛 i := by
      have : σ W * W.N = δ₁ B := div_mul_cancel₀ _ hN.ne'
      calc _ = AC * W.N * (W.ι i * W.𝓛 i) + AC * W.𝓛 i * (σ W * W.N) + 2 * W.ι i + 2 * σ W := by ring
        _ ≤ _ := by rw [hιL, this]; linarith [x.ι1]
    have e2 : Real.exp ((W.ι i + σ W) * (AC * (W.N * W.𝓛 i) + 2)) ≤ Real.exp (AC * W.N + 2 + 2 * σ W) * T ^ (δ₁ B * AC) := by
      rw [← hexp, ← Real.exp_add]; exact Real.exp_le_exp.2 e1
    have e3 : AC * (W.N * W.𝓛 i) + 2 ≤ (AC * W.N + 2) * T := by
      have : W.𝓛 i ≤ T := Real.log_le_self hT0.le
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hAC0 hN.le)]
    calc Kη * Real.exp ((W.ι i + σ W) * (AC * (W.N * W.𝓛 i) + 2)) * (AC * (W.N * W.𝓛 i) + 2)
        ≤ Kη * (Real.exp (AC * W.N + 2 + 2 * σ W) * T ^ (δ₁ B * AC)) * ((AC * W.N + 2) * T) := by
          have := x.Kη0; have := x.L0.le; gcongr
      _ = Hk := by rw [hHkdef, Real.rpow_add hT0, Real.rpow_one]; ring
  have hwP : 0 ≤ ∫ s : K2 h → ℝ, wP s := integral_nonneg fun s => Finset.prod_nonneg fun _ _ => w1_nonneg _
  set Pc : ℝ := ((h.factorial : ℝ) * (4 * h) ^ h * Real.exp ((2 * h + W.N) * (2 * h))) ^ 2 with hPc
  set Bc : ℝ := (81 * 81 * K3 ^ 4 + 3) * Kb * Kβ ^ (4 * c.A) * (Ks * Kβ * Kβ) ^ (4 * c.A) with hBc
  set Ein : ℝ := (2 * h + (e₄ * -(c.ϑ / 20) + e₄ * -(c.ϑ / 20))) + (8 * e₃ + (Fintype.card (ThetaPartIndex h ⊕ ThetaPartIndex h) : ℝ) ^ 2 / 2 +
    ((e₃ * 4 + e₂ * (4 * c.A : ℕ)) + (e₂ + C1) * (4 * c.A : ℕ))) with hEin
  set Ic : ℝ := Pc * |KG * KG * ((c.ϑ / 20)⁻¹ * (c.ϑ / 20)⁻¹)| * Bc * (∫ s : K2 h → ℝ, wP s) * T ^ Ein with hIc
  have := x.Kb0; have := x.K30; have := x.Ks1; have := x.Kβ1
  have hIc0 : 0 ≤ Ic := by positivity
  have hin : ∀ τ : ℝ × ℝ, ‖∫ s, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j 0 e₂ e₃ e₄ u u' g 0 k k' (assembleLineVariables h (τ, s))‖ ≤
      Hk * w1 τ.1 * (Hk * w1 τ.2) * Ic := by
    intro τ
    let t₁ : LineParameters h := (τ.1, 0, 0)
    let t₂ : LineParameters h := (τ.2, 0, 0)
    set F : W.K → ℂ := fun z => (g * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i 0 e₂ u t₁ ^ k * star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i 0 e₂ u' t₂) ^ k') (o₀, z) with hFdef
    have hb : ∀ (v : ℂ) (t : LineParameters h), (fun z => ArtinGalois.CoefficientwiseIntegralClaims.bb W c i 0 e₂ v t (o₀, z)) ∈ W.LenK i lb ∧
        ∀ z, ‖ArtinGalois.CoefficientwiseIntegralClaims.bb W c i 0 e₂ v t (o₀, z)‖ ≤ S := fun v t => by
      obtain ⟨b1, b2⟩ := x.bias (v + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i 0 v t) (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ, hι.le])
      have hmem := ((hpt _).2.1 _).1 b1
      refine ⟨hmem, fun z => (x.sup _ hlb _ hmem z).trans ?_⟩
      rw [(hpt _).1] at b2
      exact mul_le_mul_of_nonneg_left b2 (by positivity)
    obtain ⟨hFm, hFn⟩ := prod_facts x.hpo x.ax.pl x.ax.a3 hlg hlb hS (((hpt g).2.1 _).1 hg) (by rw [← (hpt g).1]; exact hgn)
      (hb u t₁).1 (hb u' t₂).1 (hb u t₁).2 (hb u' t₂).2 hk
    have okC : ∀ (v : ℂ) (r : ℝ), (ShiftedKernelCopy W i ψ η 0 v r).KernelCopyHypotheses₂ c.ϑ M (W.𝓛 i) (W.ι i) ∧
        (ShiftedKernelCopy W i ψ η 0 v r).cj.KernelCopyHypotheses₂ c.ϑ M (W.𝓛 i) (W.ι i) := fun v r => by
      have hg' := fun a => tame_testForm_datum x.hm x.ax hT1 x.hY (hψ a).1 (hψ a).2
      refine ⟨⟨?_, fun a => (hη a).1, fun a => (hη a).2.1, fun a => (hη a).2.2⟩, ⟨?_, fun a => ?_, fun a => ?_, fun a l hl ν => ?_⟩⟩
      · rintro ⟨_ | a, b⟩ <;> cases b <;> simp only [BracketCopyData.d, ShiftedKernelCopy] <;>
          first | exact x.good _ (tame_self (Or.inl rfl)) | exact x.good _ (hg' a).2
      · rintro ⟨_ | a, b⟩ <;> cases b <;> simp only [BracketCopyData.d, BracketCopyData.cj, ShiftedKernelCopy, st_st' x.hm x.ax.pl] <;>
          first | exact x.good _ (tame_self (Or.inr (Or.inl rfl))) | exact x.good _ (hg' a).1
      · exact Complex.conjCLE.contDiff.comp (hη a).1
      · refine (closure_mono fun ν hν => ?_).trans (hη a).2.1
        simpa [BracketCopyData.cj, ShiftedKernelCopy] using hν
      · show ‖iteratedDeriv l (Complex.conjLIE ∘ η a) ν‖ ≤ 1
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (hη a).2.2 l hl ν
    have ctx : Ctx W c i (ShiftedKernelCopy W i ψ η 0 u τ.1) (ShiftedKernelCopy W i ψ η 0 u' τ.2).cj M M1 (W.𝓛 i) (W.ι i) (T ^ e₃) F
        (lg * lb ^ (4 * c.A)) (S ^ (4 * c.A)) Kb K3 j (T ^ e₄) G KG 0 :=
      { env :=
          { hmo := x.hm, ax := x.ax.pl, mean := x.hmean, a3 := x.ax.a3, ϑ := x.ϑ, okL := (okC u τ.1).1, okR := (okC u' τ.2).2
            ι0 := hι, ιy := x.ιy, l1 := one_le_mul_of_one_le_of_one_le hlg (one_le_pow₀ hlb), Y1 := Real.one_le_rpow hT1 he₃
            hM1 := hM1, mem := hFm, nF := hFn, Kb0 := x.Kb0, triv := x.triv
            l32 := x.l32 F _ (one_le_mul_of_one_le_of_one_le hlg (one_le_pow₀ hlb)) hFm }
        j0 := by exact_mod_cast hj0
        Z0 := Real.rpow_pos_of_pos hT0 _
        Gd := x.Gd
        BoundOnStrip := x.StripBound₃
        y0 := le_rfl
        yy := by linarith [x.ϑ]
        uL := by simp [ShiftedKernelCopy]
        uR := by simp [ShiftedKernelCopy, BracketCopyData.cj] }
    have h0 := main_0 ctx vdm rfl
    have he := term_eq_integral_bracket W i ψ η 0 vdm j e₄ c x.hm x.ax.pl x.QuotientFormula (by simpa using hι) hT0 e₂ e₃ u u' g o₀
      (fun F a => (hpt F).2.2 a) k k' τ
    have hconst : ∀ s, hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i 0 u (assembleLineVariables h (τ, s)).1) = hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i 0 u t₁) ∧
        hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i 0 u' (assembleLineVariables h (τ, s)).2) = hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i 0 u' t₂) := fun s => ⟨rfl, rfl⟩
    have hFs : ∀ s, (fun z => (g * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i 0 e₂ u (assembleLineVariables h (τ, s)).1 ^ k *
        star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i 0 e₂ u' (assembleLineVariables h (τ, s)).2) ^ k') (o₀, z)) = F := fun s => rfl
    simp only [he, (hconst _).1, (hconst _).2, hFs, integral_const_mul]
    rw [norm_mul]
    refine mul_le_mul ?_ (h0.trans ?_) (norm_nonneg _) (by have := w1_nonneg τ.1; have := w1_nonneg τ.2; positivity)
    · have hp : ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_pow]
        refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
        simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      have h1 := hhat u hu t₁; have h2 := hhat u' hu' t₂
      calc _ ≤ 1 * 1 * ((Hk * w1 τ.1) * (Hk * w1 τ.2)) := by
            gcongr
            exact mul_nonneg hHk0 (w1_nonneg _)
        _ = _ := by ring
    · have hP : PBd h (j : ℝ) (W.𝓛 i) (T ^ e₄) (2 * W.ι i) (-(c.ϑ / 20)) (-(c.ϑ / 20)) ≤
          Pc * T ^ (2 * h + (e₄ * -(c.ϑ / 20) + e₄ * -(c.ϑ / 20))) := by
        have ej : (2 * (h : ℝ) + j) * (h * (2 * W.ι i)) ≤ (2 * h + W.N) * (2 * h) := by
          have : (j : ℝ) * W.ι i ≤ W.N := by
            refine (mul_le_mul_of_nonneg_right hjN hι.le).trans (le_of_eq ?_)
            rw [mul_assoc, mul_comm (W.𝓛 i), hιL, mul_one]
          have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * h by positivity)
          have := mul_le_mul_of_nonneg_left x.ι1 (show (0 : ℝ) ≤ 4 * h * h by positivity)
          linarith
        rw [PBd, hexp, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, mul_pow, rpow_pow_eq_rpow_mul hT0.le, mul_assoc, ← Real.rpow_add hT0]
        rw [show (h : ℝ) * (2 : ℕ) + (e₄ * -(c.ϑ / 20) + e₄ * -(c.ϑ / 20)) =
          2 * h + (e₄ * -(c.ϑ / 20) + e₄ * -(c.ϑ / 20)) by push_cast; ring]
        rw [hPc]; gcongr
      have hB := bracketBound_le_rpow (c := c) (h := h) (C1 := C1) hT1 hexp x.ϑ1 he₂ he₃ x.Kb0 x.K30 x.Ks1 x.Kβ1
      have hP0 : 0 ≤ PBd h (j : ℝ) (W.𝓛 i) (T ^ e₄) (2 * W.ι i) (-(c.ϑ / 20)) (-(c.ϑ / 20)) := by unfold PBd; positivity
      exact fin_le hP (le_abs_self _) hB hwP hP0 (abs_nonneg _) (by unfold BBd MBd NBd; positivity)
        (by rw [hEin, ← Real.rpow_add hT0])
  refine (int_le hint (((w1_int.const_mul Hk).mul_prod (w1_int.const_mul Hk)).mul_const Ic) hin).trans (le_of_eq ?_)
  rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul (fun a => Hk * w1 a) (fun a => Hk * w1 a), integral_const_mul,
    hIc, hHkdef, show BracketExponent B c h e₂ e₃ e₄ C1 = (δ₁ B * AC + 1) + (δ₁ B * AC + 1) + Ein by rw [BracketExponent, hEin, hAC]; ring,
    Real.rpow_add hT0 (δ₁ B * AC + 1 + (δ₁ B * AC + 1)) Ein, Real.rpow_add hT0 (δ₁ B * AC + 1) (δ₁ B * AC + 1), Cst]
  ring

end ArtinGaloisProofs.EmptyConfigurationTerm
