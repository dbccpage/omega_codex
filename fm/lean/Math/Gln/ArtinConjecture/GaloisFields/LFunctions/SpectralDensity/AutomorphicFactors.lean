import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.DensityOnLine
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem X_ge_one {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.X e := by
  show 1 ≤ Tw.T e ^ Tw.N
  exact one_le_pow₀ (T_ge_one Tw e)

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem eps_bound (Tw : Tower2 k) (i : Fam Tw) (ρ : Form k) (K₁ M : ℝ)
    (h : ∀ u : ℂ, |u.re| ≤ M → ‖eps Tw i ρ u‖ ≤ K₁ * Tw.X i.1 ^ (-((base T).rank ρ * u.re))) (u : ℂ)
    (h0 : 0 ≤ u.re) (h1 : u.re ≤ M) : ‖eps Tw i ρ u‖ ≤ max K₁ 0 := by
  have hb := h u (by rw [abs_of_nonneg h0]; exact h1)
  have hX := X_ge_one Tw i.1
  have hp : Tw.X i.1 ^ (-((base T).rank ρ * u.re)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX (by have : (0:ℝ) ≤ (base T).rank ρ := Nat.cast_nonneg _; nlinarith)
  have hp0 : 0 ≤ Tw.X i.1 ^ (-((base T).rank ρ * u.re)) := Real.rpow_nonneg (by linarith) _
  rcases le_total 0 K₁ with hk | hk
  · rw [max_eq_left hk]; exact le_trans hb (by nlinarith)
  · rw [max_eq_right hk]; exact le_trans hb (mul_nonpos_of_nonpos_of_nonneg hk hp0)

theorem epsilonFactor_differentiable_and_bounded (A : Ana) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hk : BaseField k) (R : ℕ) (Tw : Tower2 k) (n : ℕ) (hN : Tw.N = 2 * n + 1) (hNR : R < Tw.N)
    (M : ℝ) {m : ℕ} (π : Fin m → (base T).Form) (hrR : ∀ a, (base T).rank (π a) ≤ R) (i : Fam Tw) :
    (∀ a, Differentiable ℂ (eps Tw i (π a))) ∧ ∃ Ke : ℝ, ∀ a (u : ℂ), 0 ≤ u.re → u.re ≤ M → ‖eps Tw i (π a) u‖ ≤ Ke := by
  have htfe : ∀ a, ∃ K₁ > (0 : ℝ), ∀ i : Fam Tw, Differentiable ℂ (eps Tw i (π a)) ∧ ∀ u : ℂ, |u.re| ≤ M →
      K₁⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * u.re)) ≤ ‖eps Tw i (π a) u‖ ∧
        ‖eps Tw i (π a) u‖ ≤ K₁ * Tw.X i.1 ^ (-((base T).rank (π a) * u.re)) := fun a =>
    ((A.functionalEquation₃ k k' _ K hS T gc hk) Tw n (π a) hN (by have := hrR a; omega)).2 M
  choose Ka hKa0 hKa using htfe
  refine ⟨fun a => (hKa a i).1, ∑ a, max (Ka a) 0, fun a u h0 h1 => ?_⟩
  exact le_trans (eps_bound T Tw i (π a) (Ka a) M (fun u hu => ((hKa a i).2 u hu).2) u h0 h1)
    (Finset.single_le_sum (f := fun b => max (Ka b) 0) (fun b _ => le_max_right _ _) (Finset.mem_univ a))

set_option maxHeartbeats 800000 in
theorem continuedAsai_norm_le_exp_rpow (A : Ana) (hk : BaseField k) (Tw : Tower2 k) (n : ℕ) {m : ℕ} (π : Fin m → (base T).Form) :
    (∀ a, IsAs (W0 T Tw n gc) (-1) (π a) (AsC (W0 T Tw n gc) (-1) (π a))) ∧
    (∀ a, IsAs (W0 T Tw n gc) 1 ((base T).star (π a)) (AsC (W0 T Tw n gc) 1 ((base T).star (π a)))) ∧
    ∃ CA : ℝ, ∀ a (u : ℂ), 0 ≤ u.re → ‖AsC (W0 T Tw n gc) (-1) (π a) u‖ ≤ CA * Real.exp (‖u‖ ^ (3 / 2 : ℝ)) := by
  have has : ∀ (cc : ℤˣ) (ρ : (base T).Form), (∃ G, IsAs (W0 T Tw n gc) cc ρ G) ∧ ∃ C : ℝ, ∀ u : ℂ, -th ρ.out.1.n / 2 ≤ u.re →
      ‖AsC (W0 T Tw n gc) cc ρ u‖ ≤ C * Real.exp (‖u‖ ^ (3 / 2 : ℝ)) := fun cc ρ => (A.as k k' _ K hS T gc hk) Tw n cc ρ
  refine ⟨fun a => isAs_choose _ (-1) (π a) (has (-1) (π a)).1,
    fun a => isAs_choose _ 1 ((base T).star (π a)) (has 1 ((base T).star (π a))).1, ?_⟩
  have hCA : ∀ a, ∃ C : ℝ, ∀ u : ℂ, 0 ≤ u.re → ‖AsC (W0 T Tw n gc) (-1) (π a) u‖ ≤ C * Real.exp (‖u‖ ^ (3 / 2 : ℝ)) := by
    intro a
    obtain ⟨C, hC⟩ := (has (-1) (π a)).2
    exact ⟨C, fun u hu => hC u (by have := th_pos (π a).out.1.n; linarith)⟩
  choose CAa hCAa using hCA
  refine ⟨∑ a, |CAa a|, fun a u hu => le_trans (hCAa a u hu) (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun b => |CAa b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a))) (by positivity))⟩

set_option maxHeartbeats 800000 in
theorem pairFactor_bounds_on_strip (A : Ana) (hk : BaseField k) (R : ℕ) (Tw : Tower2 k) (n : ℕ) (M σ : ℝ) (hM1 : 1 ≤ M) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ th R / 10) {m : ℕ} (π : Fin m → (base T).Form) (hrR : ∀ a, (base T).rank (π a) ≤ R) :
    (∀ a b, IsEntireRankinSelbergExtension (W0 T Tw n gc) ((base T).star (π a)) (π b) (DEz (W0 T Tw n gc) ((base T).star (π a)) (π b))) ∧
    (∀ a b, IsEntireRankinSelbergExtension (W0 T Tw n gc) (π a) ((base T).star (π b)) (DEz (W0 T Tw n gc) (π a) ((base T).star (π b)))) ∧
    (∀ a b, IsEntireRankinSelbergExtension (W0 T Tw n gc) (π a) (π b) (DEz (W0 T Tw n gc) (π a) (π b))) ∧
    (∀ a b (s : ℝ), DEz (W0 T Tw n gc) (π a) (π b) (s * I) ≠ 0) ∧
    (∃ C1 N1 : ℝ, 0 ≤ N1 ∧ ∀ a b (z : ℂ), -2 * M ≤ z.re → z.re ≤ -2 * σ →
      ‖ContinuedRankinSelbergFunction (W0 T Tw n gc) ((base T).star (π a)) (π b) z‖ ≤ C1 * (1 + ‖z‖) ^ N1) ∧
    (∃ C2 N2 : ℝ, 0 ≤ N2 ∧ ∀ a b (z : ℂ), 2 * σ ≤ z.re → z.re ≤ 2 * M →
      ‖ContinuedRankinSelbergFunction (W0 T Tw n gc) (π a) ((base T).star (π b)) z‖ ≤ C2 * (1 + ‖z‖) ^ N2) ∧
    (∃ C3 N3 : ℝ, 0 ≤ N3 ∧ ∀ a b (s : ℝ), ‖(ContinuedRankinSelbergFunction (W0 T Tw n gc) (π a) (π b) (s * I))⁻¹‖ ≤ C3 * (1 + |s|) ^ N3) := by
  have hB : (base T).toPlaces.HasBoundedNormMultiplicity := A.pl k
  have hθ := th_pos R
  obtain ⟨A₀, hA₀⟩ := A.a4 k k' L K hS T hk
  obtain ⟨C4, hC4, h4all⟩ := hA₀ (max A₀ R) (le_max_left _ _)
  set c4 : Consts := ⟨max A₀ R, 0, C4⟩
  have h4 : (W0 T Tw n gc).A4 c4 := h4all 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hR4 : R ≤ c4.R := by
    show R ≤ 2 * max A₀ R + 1
    have := le_max_right A₀ R; omega
  obtain ⟨hb41a, hb41b⟩ := A.b41 k k' L K hS T gc hk
  have hrS : ∀ ρ : (base T).Form, (base T).rank ((base T).star ρ) = (base T).rank ρ := fun ρ => (hb41b ρ).2.1
  have hcS : ∀ ρ : (base T).Form, (base T).cond ((base T).star ρ) = (base T).cond ρ := fun ρ => (hb41b ρ).2.2.1
  have hrSR : ∀ a, (base T).rank ((base T).star (π a)) ≤ R := fun a => by rw [hrS]; exact hrR a
  have hc1 : ∀ ρ : (base T).Form, 1 ≤ (base T).cond ρ := fun ρ => (h4.rank ρ).2
  obtain ⟨K₁, hK₁⟩ := hb41a R
  set Kd := max K₁ 0
  have hKd : 0 ≤ Kd := le_max_right _ _
  have hdat : ∀ ρ : (base T).Form, (base T).rank ρ ≤ R → ∀ p, ‖(W0 T Tw n gc).dat ρ p‖ ≤ Kd * (nm p : ℝ) ^ (-th R) := by
    intro ρ hρ p
    refine le_trans (norm_off_le _ _ p) (le_trans (hK₁ ρ p hρ) ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨CL, hCL⟩ := A.l1 k k' L K hS T gc hk R
  obtain ⟨KL, hKL⟩ := hCL Tw n (2 * M) (by linarith)
  have hex2 : ∀ ρ ρ' : (base T).Form, (base T).rank ρ ≤ R → (base T).rank ρ' ≤ R →
      IsEntireRankinSelbergExtension (W0 T Tw n gc) ρ ρ' (DEz (W0 T Tw n gc) ρ ρ') ∧ ∀ z : ℂ, -(2 * M) ≤ z.re → z.re ≤ 1 →
        ‖DEz (W0 T Tw n gc) ρ ρ' z‖ ≤ KL * ((base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖)) ^ (CL * (2 * M)) := by
    intro ρ ρ' h1 h2
    obtain ⟨G, hG1, hG2⟩ := hKL ρ ρ' h1 h2
    rw [entireRankinSelberg_eq_of_extension _ hG1]; exact ⟨hG1, hG2⟩
  have hDE1 := fun a b => (hex2 ((base T).star (π a)) (π b) (hrSR a) (hrR b)).1
  have hDE2 := fun a b => (hex2 (π a) ((base T).star (π b)) (hrR a) (hrSR b)).1
  have hDE3 := fun a b => (hex2 (π a) (π b) (hrR a) (hrR b)).1
  set Q : ℝ := ∏ a, (base T).cond (π a)
  have hcQ : ∀ a, (base T).cond (π a) ≤ Q := fun a => single_le_prod_univ_of_one_le (fun b => (base T).cond (π b)) (fun b => hc1 _) a
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun a _ => le_trans zero_le_one (hc1 _)
  set E := CL * (2 * M)
  have hXQ : ∀ a b, 1 ≤ (base T).cond (π a) * (base T).cond (π b) ∧
      (base T).cond (π a) * (base T).cond (π b) ≤ Q * Q := fun a b =>
    ⟨one_le_mul_of_one_le_of_one_le (hc1 _) (hc1 _), mul_le_mul (hcQ a) (hcQ b) (le_trans zero_le_one (hc1 _)) hQ0⟩
  set CD : ℝ := |KL| * (2 * (Q * Q)) ^ |E|
  have hCD : 0 ≤ CD := by positivity
  have hσh : σ ≤ 1 / 2 := by linarith [th_le_one R]
  have hee : ∀ (ρ ρ' : (base T).Form) (z : ℂ), 2 * σ ≤ |z.re| → 2 * σ ≤ ‖ee ρ ρ' z‖ := by
    intro ρ ρ' z hz
    unfold ee; split
    · exact le_trans hz (Complex.abs_re_le_norm z)
    · simp; linarith
  have hDz : ∀ a b (z : ℂ), -(2 * M) ≤ z.re → z.re ≤ 1 →
      ‖DEz (W0 T Tw n gc) ((base T).star (π a)) (π b) z‖ ≤ CD * (1 + ‖z‖) ^ |E| := by
    intro a b z h1 h2
    have hb := (hex2 ((base T).star (π a)) (π b) (hrSR a) (hrR b)).2 z h1 h2
    rw [hcS] at hb
    exact le_trans hb (cond_bound KL _ (Q * Q) 2 ‖z‖ E (hXQ a b).1 (hXQ a b).2 (norm_nonneg _) (by norm_num) le_rfl)
  have hDz' : ∀ a b (z : ℂ), -(2 * M) ≤ z.re → z.re ≤ 1 →
      ‖DEz (W0 T Tw n gc) (π a) ((base T).star (π b)) z‖ ≤ CD * (1 + ‖z‖) ^ |E| := by
    intro a b z h1 h2
    have hb := (hex2 (π a) ((base T).star (π b)) (hrR a) (hrSR b)).2 z h1 h2
    rw [hcS] at hb
    exact le_trans hb (cond_bound KL _ (Q * Q) 2 ‖z‖ E (hXQ a b).1 (hXQ a b).2 (norm_nonneg _) (by norm_num) le_rfl)
  refine ⟨hDE1, hDE2, hDE3, fun a b s => entireRankinSelberg_ne_zero_imaginaryAxis _ h4 (le_trans (hrR a) hR4) (le_trans (hrR b) hR4) (hDE3 a b) s,
    ⟨CD / (2 * σ), |E|, abs_nonneg _, fun a b z h1 h2 => ?_⟩, ⟨CD / (2 * σ) + Real.exp (Kd * S0 (B := base T) Kd (th R)),
      |E|, abs_nonneg _, fun a b z h1 h2 => ?_⟩, ?_⟩
  · rw [DE_eq_DEz_div_ee, norm_div]
    have hz := hDz a b z (by linarith) (by linarith)
    have he := hee ((base T).star (π a)) (π b) z (by rw [abs_of_neg (by linarith)]; linarith)
    calc ‖DEz (W0 T Tw n gc) ((base T).star (π a)) (π b) z‖ / ‖ee ((base T).star (π a)) (π b) z‖
        ≤ CD * (1 + ‖z‖) ^ |E| / (2 * σ) := div_le_div₀ (by positivity) hz (by positivity) he
      _ = _ := by ring
  · have hz1 : 1 ≤ (1 + ‖z‖) ^ |E| := Real.one_le_rpow (by linarith [norm_nonneg z]) (abs_nonneg _)
    by_cases hz : z.re ≤ 1
    · rw [DE_eq_DEz_div_ee, norm_div]
      have hb := hDz' a b z (by linarith) hz
      have he := hee (π a) ((base T).star (π b)) z (by rw [abs_of_pos (by linarith)]; linarith)
      calc ‖DEz (W0 T Tw n gc) (π a) ((base T).star (π b)) z‖ / ‖ee (π a) ((base T).star (π b)) z‖
          ≤ CD * (1 + ‖z‖) ^ |E| / (2 * σ) := div_le_div₀ (by positivity) hb (by positivity) he
        _ ≤ _ := by
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (Kd * S0 (B := base T) Kd (th R))]) (by positivity)
    · push Not at hz
      rw [DE_eq_DEz_div_ee, isEntireRankinSelbergExtension_val _ (hDE2 a b) (by linarith)]
      obtain ⟨x1, -, x3⟩ := tsum_sh_le hB hKd hθ (hdat (π a) (hrR a)) (u := z) (by linarith)
      have hy : ∀ p, ‖st ((W0 T Tw n gc).dat ((base T).star (π b))) p‖ ≤ Kd := fun p => by
        unfold st; rw [Complex.norm_conj]
        exact le_trans (hdat _ (hrSR b) _) (by have := rpow_neg_le_one hB (bar p) (y := th R) hθ.le; nlinarith)
      have he := norm_exp_pairing_le hB x1 hy x3 hKd
      calc ‖D (sh ((W0 T Tw n gc).dat (π a)) z) (st ((W0 T Tw n gc).dat ((base T).star (π b))))‖
          ≤ Real.exp (Kd * S0 (B := base T) Kd (th R)) := he
        _ ≤ Real.exp (Kd * S0 (B := base T) Kd (th R)) * (1 + ‖z‖) ^ |E| := by
            nlinarith [Real.exp_pos (Kd * S0 (B := base T) Kd (th R))]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [div_nonneg hCD (by linarith : (0:ℝ) ≤ 2 * σ)]) (by positivity)
  · obtain ⟨Kb, hKb, hbr⟩ := h4.brumleyBound₂
    refine ⟨Kb⁻¹ * (Q * Q) ^ C4, C4, by linarith, fun a b s => ?_⟩
    have h := norm_inv_pairFactor_imaginaryAxis_le _ h4 (π a) (π b) (le_trans (hrR a) hR4) (le_trans (hrR b) hR4) (hDE3 a b) Kb hKb
      (fun s => hbr (π a) (π b) (le_trans (hrR a) hR4) (le_trans (hrR b) hR4) s) s
    refine le_trans h ?_
    rw [Real.mul_rpow (by linarith [(hXQ a b).1]) (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hKb.le)) (by positivity)
    exact Real.rpow_le_rpow (by linarith [(hXQ a b).1]) (hXQ a b).2 (by linarith)

end ArtinGaloisProofs.a12_s4
