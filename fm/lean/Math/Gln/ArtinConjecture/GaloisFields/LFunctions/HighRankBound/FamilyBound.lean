import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.SignTermHolomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma y_pos' : 0 < c.y := ArtinGaloisProofs.IdlePieceBound.y_pos

def SignTermBound (Kν εM KM Xp Lk Bd σ₁ : ℝ) (R k : ℕ) : ℝ :=
  Kν * (εM * Bd * k * (Kν * Lk) ^ k) + εM * (Bd * (Kν * Lk) ^ k) +
    (R + 1) * (KM * (Bd * (((R : ℝ) + 1) * KM * Lk) ^ k) * Xp ^ (-((R + 1 : ℕ) : ℝ) * σ₁))

theorem fam_bound {e₂ : ℝ} {a₀ : B.P → ℂ} {med : List (B.P → ℂ)} {r : ℕ} {lg : Fin r → B.P → ℂ}
    {M₀ Km₀ Mb₀ M₁ Km₁ Mb₁ : ℝ} {P₀ nla nlo : ℕ}
    (H₀ : ∀ s : Finset (Fin r), IntegrandHolomorphyHypotheses W c i a₀ (laS lg s) (loS med lg s) (W.ι i) M₀ Km₀ Mb₀ P₀ nla nlo)
    (H₁ : ∀ s : Finset (Fin r), IntegrandHolomorphyHypotheses W c i a₀ (laS lg s) (loS med lg s) (W.ι i + c.y) M₁ Km₁ Mb₁ P₀ nla nlo)
    {Kν εM KM : ℝ} (X₀ : MeasureLineHypotheses W c i (W.ι i) Kν) (X₁ : MeasureLineHypotheses W c i (W.ι i + c.y) Kν) (hK1 : 1 ≤ Kν)
    (hεM : 0 ≤ εM)
    (hMove : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ W.ι i ≤ ξ.2.re ∧ ξ.2.re ≤ W.ι i + c.y) → ‖Φ cf‖ ≤ b) →
      (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a)))
          {s | ∀ a, W.ι i ≤ (s a).re ∧ (s a).re ≤ W.ι i + c.y} ∧
        ∀ t : Fin k → ℝ, DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I)))
          {w | W.ι i < w.re ∧ w.re < W.ι i + c.y}) →
      ‖W.nu c i (W.ι i) Φ - W.nu c i (W.ι i + c.y) Φ‖ ≤ εM * b)
    (hXp : 1 ≤ W.X i) (hKM : 0 ≤ KM)
    (hJetProductMassStatement : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i + c.y ∧ |ξ.2.im| ≤ 3 * W.H c i) →
        ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) →
        ‖W.nu c i (W.ι i + c.y) Φ‖ ≤ KM * W.X i ^ (-(r : ℝ) * (W.ι i + c.y)) * b)
    (hcut : LabelledConfigurationBounds.CutInt) (hY : 1 ≤ W.T i ^ e₂) {L4 L3 : ℝ}
    (hkc4 : Continuous (kY (W.T i ^ e₂) (4 * W.ι i))) (hL4 : 0 ≤ L4)
    (hkb4 : ∀ θ, ‖kY (W.T i ^ e₂) (4 * W.ι i) θ‖ ≤ L4 * (1 + θ ^ 2)⁻¹)
    (hkc3 : Continuous (kY (W.T i ^ e₂) (3 * c.y))) (hL3 : 0 ≤ L3)
    (hkb3 : ∀ θ, ‖kY (W.T i ^ e₂) (3 * c.y) θ‖ ≤ L3 * (1 + θ ^ 2)⁻¹)
    (hι : 0 < W.ι i) (hιy : W.ι i ≤ c.y / 100) (hy1 : 3 * c.y + W.ι i ≤ 1)
    (hr : (1 + r) * c.R ≤ P₀)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hgb : ∀ u : ℂ, 0 ≤ u.re → ‖g u‖ ≤ W.T i) {Kk : ℝ} (hKk : 0 ≤ Kk)
    (hkk : ∀ α : ℂ, 0 < α.re → α.re ≤ 1 → ‖kk α‖ ≤ Kk / α.re * (1 + α.im ^ 2)⁻¹)
    (hkkd : DifferentiableOn ℂ kk {α | 0 < α.re}) :
    ‖∫ t : ℝ, let u : ℂ := (3 * W.ι i : ℝ) + t * I
      ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * g u *
        main W c i e₂ (c.R < ·) (sh a₀ u) (med.map (sh · u)) fun k => sh (lg k) u‖ ≤
      (W.X i ^ (c.A - 1)) ^ (c.y + 3 * W.ι i) * W.T i * (Kk / (c.y + 3 * W.ι i)) * Real.pi *
        ∑ s : Finset (Fin r), SignTermBound Kν εM KM (W.X i) L3 (BdI Km₁ M₁ P₀ nla nlo) (W.ι i + c.y) c.R s.card := by
  have hy := y_pos' (c := c)
  set Xa := W.X i ^ (c.A - 1) with hXa
  have hXa1 : 1 ≤ Xa := one_le_pow₀ hXp
  have hXa0 : 0 < Xa := by linarith
  set T0s : Finset (Fin r) → ℂ → ℂ := fun s u =>
    T0 (W := W) (c := c) (i := i) e₂ a₀ (laS lg s) (loS med lg s) s.card u with hT0s
  set Fm : ℂ → ℂ := fun u => ((Xa : ℝ) : ℂ) ^ u * kk u * g u * ∑ s : Finset (Fin r), (-1) ^ s.card * T0s s u
    with hFm
  have e1 : (∫ t : ℝ, let u : ℂ := (3 * W.ι i : ℝ) + t * I
      ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * g u *
        main W c i e₂ (c.R < ·) (sh a₀ u) (med.map (sh · u)) fun k => sh (lg k) u) =
      ∫ t : ℝ, Fm (((3 * W.ι i : ℝ) : ℂ) + t * I) := by
    congr 1; funext t; simp only [hFm, hT0s, main_eq]; rfl
  rw [e1]
  have hlen : ∀ s : Finset (Fin r), (1 + s.card) * c.R ≤ P₀ := fun s => by
    have : s.card ≤ r := by simpa using Finset.card_le_univ s
    calc (1 + s.card) * c.R ≤ (1 + r) * c.R := by gcongr
      _ ≤ P₀ := hr
  set UU : Set ℂ := {w | 2 * W.ι i < w.re ∧ w.re < c.y + 4 * W.ι i} with hUUdef
  have hUU : IsOpen UU := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hT0r : ∀ s : Finset (Fin r), DifferentiableOn ℂ (T0s s) UU ∧
      ∀ u ∈ UU, ‖T0s s u‖ ≤ Kν * (BdI Km₀ M₀ P₀ nla nlo * (Kν * L4) ^ s.card) := fun s =>
    T0_reg (H₀ s) hkc4 hL4 hkb4 (by linarith) X₀ (by rw [abs_of_pos hι]) s.card (hlen s) UU hUU
      (fun w hw => ⟨by linarith [hw.1], by linarith [hw.1]⟩)
  have hFd : DifferentiableOn ℂ Fm UU := by
    refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_) hg.differentiableOn) ?_
    · exact fun w _ => (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hXa0.ne'))).differentiableWithinAt
    · exact hkkd.mono fun w hw => by simp only [Set.mem_ofPred_eq]; linarith [hw.1]
    · exact DifferentiableOn.fun_sum fun s _ => (hT0r s).1.const_mul _
  set SB := ∑ s : Finset (Fin r), Kν * (BdI Km₀ M₀ P₀ nla nlo * (Kν * L4) ^ s.card) with hSB
  have hstrip : {w : ℂ | 3 * W.ι i ≤ w.re ∧ w.re ≤ c.y + 3 * W.ι i} ⊆ UU :=
    fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hsumb : ∀ u ∈ UU, ‖∑ s : Finset (Fin r), (-1) ^ s.card * T0s s u‖ ≤ SB := by
    intro u hu
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (hT0r s).2 u hu
  have hline := ArtinGaloisProofs.DeterminantLineShift.line_shift Fm (3 * W.ι i) (c.y + 3 * W.ι i)
    (Xa ^ (c.y + 3 * W.ι i) * (Kk / (3 * W.ι i)) * W.T i * SB) (by linarith)
    (hFd.continuousOn.mono hstrip) (hFd.mono fun w hw => hstrip ⟨hw.1.le, hw.2.le⟩) (by
      intro w h1 h2
      have hw := hstrip ⟨h1, h2⟩
      have hw0 : 0 < w.re := by linarith
      simp only [hFm, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hXa0]
      have f1 : Xa ^ w.re ≤ Xa ^ (c.y + 3 * W.ι i) := Real.rpow_le_rpow_of_exponent_le hXa1 h2
      have f2 : ‖kk w‖ ≤ Kk / (3 * W.ι i) * (1 + w.im ^ 2)⁻¹ := by
        refine (hkk w hw0 (by linarith)).trans ?_
        gcongr
      have f3 := hgb w hw0.le
      have f4 := hsumb w hw
      have hSB0 : 0 ≤ SB := (norm_nonneg _).trans f4
      have hTn : 0 ≤ W.T i := (norm_nonneg _).trans f3
      calc Xa ^ w.re * ‖kk w‖ * ‖g w‖ * ‖∑ s : Finset (Fin r), (-1) ^ s.card * T0s s w‖ ≤
          Xa ^ (c.y + 3 * W.ι i) * (Kk / (3 * W.ι i) * (1 + w.im ^ 2)⁻¹) * W.T i * SB := by
            apply mul_le_mul (mul_le_mul (mul_le_mul f1 f2 (norm_nonneg _) (by positivity)) f3 (norm_nonneg _)
              (by positivity)) f4 (norm_nonneg _) (by positivity)
        _ = _ := by ring)
  have e2 : ((3 * W.ι i : ℝ) : ℂ) = (((3 * W.ι i : ℝ)) : ℂ) := rfl
  rw [← hline]
  set STB := ∑ s : Finset (Fin r), SignTermBound Kν εM KM (W.X i) L3 (BdI Km₁ M₁ P₀ nla nlo) (W.ι i + c.y) c.R s.card
    with hSTB
  have hpt : ∀ t : ℝ, ‖Fm (((c.y + 3 * W.ι i : ℝ) : ℂ) + t * I)‖ ≤
      Xa ^ (c.y + 3 * W.ι i) * (Kk / (c.y + 3 * W.ι i)) * W.T i * STB * (1 + t ^ 2)⁻¹ := by
    intro t
    set u : ℂ := ((c.y + 3 * W.ι i : ℝ) : ℂ) + t * I with hu
    have hure : u.re = c.y + 3 * W.ι i := by simp [hu]
    have huim : u.im = t := by simp [hu]
    simp only [hFm, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hXa0, hure]
    have f2 : ‖kk u‖ ≤ Kk / (c.y + 3 * W.ι i) * (1 + t ^ 2)⁻¹ := by
      have := hkk u (by rw [hure]; linarith) (by rw [hure]; linarith)
      rwa [hure, huim] at this
    have f3 := hgb u (by rw [hure]; linarith)
    have hTn : 0 ≤ W.T i := (norm_nonneg _).trans f3
    have f4 : ‖∑ s : Finset (Fin r), (-1) ^ s.card * T0s s u‖ ≤ STB := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact term_bound (H₀ s) (H₁ s) X₀ X₁ hK1 hεM hMove hXp hKM hJetProductMassStatement hcut hY hι (by linarith) (by linarith)
        (by linarith) hkc3 hL3 hkb3 (by linarith) hι le_rfl (by linarith) le_rfl (by linarith) u
        (by rw [hure]; linarith) (by rw [hure]; linarith) s.card (hlen s)
    have hboundNonneg : 0 ≤ STB := (norm_nonneg _).trans f4
    calc Xa ^ (c.y + 3 * W.ι i) * ‖kk u‖ * ‖g u‖ * ‖∑ s : Finset (Fin r), (-1) ^ s.card * T0s s u‖ ≤
        Xa ^ (c.y + 3 * W.ι i) * (Kk / (c.y + 3 * W.ι i) * (1 + t ^ 2)⁻¹) * W.T i * STB := by
          apply mul_le_mul (mul_le_mul (mul_le_mul le_rfl f2 (norm_nonneg _) (by positivity)) f3 (norm_nonneg _)
            (by positivity)) f4 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  ring

end ArtinGaloisProofs.A6High
