import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MatchedResidues
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MatchedResidueSum
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues

theorem summable_primeNorm_rpow_neg {B : Places} (hB : B.HasBoundedNormMultiplicity) {s : ℝ} (hs : 1 < s) :
    Summable fun p : B.P => ((nm p : ℕ) : ℝ) ^ (-s) := by
  obtain ⟨-, Mc, hM⟩ := hB
  have hg : Summable fun j : ℕ => (Mc : ℝ) * (j : ℝ) ^ (-s) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  refine summable_of_sum_le (c := ∑' j : ℕ, (Mc : ℝ) * (j : ℝ) ^ (-s))
    (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun u => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : B.P => nm p) (t := u.image fun p => nm p)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (Summable.sum_le_tsum _ (fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hg)
  have hc : (u.filter fun p => nm p = j).card ≤ Mc := by
    have h1 : ((u.filter fun p => nm p = j) : Set B.P) ⊆ {p | nm p = j} := by
      intro p hp
      simpa using (Finset.mem_filter.1 hp).2
    have h2 := Set.ncard_le_ncard h1 (hM j).1
    rw [Set.ncard_coe_finset] at h2
    exact h2.trans (hM j).2
  rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem entireRankinSelberg_eq_of_isEntireExtension {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (g : ℂ → ℂ) (hg : IsEntireRankinSelbergExtension W π π' g) : DEz W π π' = g := by
  have hex : ∃ G, IsEntireRankinSelbergExtension W π π' G := ⟨g, hg⟩
  have hc := hex.choose_spec
  unfold DEz
  rw [dif_pos hex]
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : hex.choose =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [hU.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    rw [hc.2 z hz, hg.2 z hz]
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hc.1.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.1.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 1) heq
  funext z
  exact this (Set.mem_univ z)

theorem norm_inv_asaiProduct_neg_le_exp_two_mul_tsum {B : Base} (a : B.P → ℂ) (u : B.P → ℝ) (hu : Summable u) (h1 : ∀ p, ‖a p‖ ≤ u p)
    (h2 : ∀ p, ‖a p * a (bar p)‖ ≤ u p) : ‖(Apm (-1) a)⁻¹‖ ≤ Real.exp (2 * ∑' p, u p) := by
  unfold Apm
  rw [← Complex.exp_neg, Complex.norm_exp]
  refine Real.exp_le_exp.2 (le_trans (Complex.neg_re _ ▸ neg_le_abs _ |>.trans (Complex.abs_re_le_norm _)) ?_)
  have hA : ‖∑' p, mu p * a p / (Real.sqrt (deg p) : ℂ)‖ ≤ ∑' p, u p := by
    refine tsum_of_norm_bounded hu.hasSum fun p => ?_
    rw [norm_div, norm_mul]
    have hmu : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp
    have hd : (1 : ℝ) ≤ ‖(Real.sqrt (deg p) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.one_le_sqrt.2 (by simp only [deg]; exact Nat.one_le_cast.2 p.1.2.2.pos)
    calc ‖mu p‖ * ‖a p‖ / ‖(Real.sqrt (deg p) : ℂ)‖ ≤ ‖mu p‖ * ‖a p‖ := div_le_self (by positivity) hd
      _ ≤ 1 * u p := mul_le_mul hmu (h1 p) (norm_nonneg _) zero_le_one
      _ = u p := one_mul _
  have hB : ‖pr a a‖ ≤ ∑' p, u p := tsum_of_norm_bounded hu.hasSum h2
  calc ‖(((-1 : ℤˣ) : ℤ) : ℂ) * ∑' p, mu p * a p / (Real.sqrt (deg p) : ℂ) + pr a a / 2‖
      ≤ ‖(((-1 : ℤˣ) : ℤ) : ℂ) * ∑' p, mu p * a p / (Real.sqrt (deg p) : ℂ)‖ + ‖pr a a / 2‖ := norm_add_le _ _
    _ ≤ ∑' p, u p + ∑' p, u p := by
        gcongr
        · rw [norm_mul]; simpa using hA
        · rw [norm_div]; simp only [Complex.norm_ofNat]
          linarith [norm_nonneg (pr a a)]
    _ = 2 * ∑' p, u p := by ring

theorem le_exp_self (y : ℝ) : y ≤ Real.exp y := le_trans (by linarith) (Real.add_one_le_exp y)

theorem norm_line (M : ℝ) (hM : 0 ≤ M) {m : ℕ} (t : Fin m → ℝ) (a : Fin m) : ‖line M t a‖ ≤ M + |t a| := by
  unfold line
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hM]

theorem g0_bound {m : ℕ} (x : Fin m → ℂ) (M : ℝ) (hM : 0 ≤ M) (t : Fin m → ℝ) :
    ‖g0 x (line M t)‖ ≤ Real.exp (∑ a, ∑ b, (2 * M + |t a| + |t b|) +
      ∑ a, (M ^ 2 + ‖x a‖ * M + ‖x a‖ * |t a| - t a ^ 2)) := by
  unfold g0
  rw [norm_mul, Complex.norm_exp, Real.exp_add]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.exp_pos _).le
  · rw [Complex.norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
    rw [Complex.norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => ?_
    have h0 : 0 ≤ 2 * M + |t a| + |t b| := by positivity
    split_ifs
    · refine le_trans ((norm_add_le _ _).trans ?_) (le_exp_self _)
      linarith [norm_line M hM t a, norm_line M hM t b]
    · simpa using Real.one_le_exp h0
  · refine Real.exp_le_exp.2 ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : ((line M t a) ^ 2).re = M ^ 2 - t a ^ 2 := by
      simp [line, pow_two, Complex.mul_re]
    have h2 : (x a * line M t a).re = (x a).re * M - (x a).im * t a := by
      simp [line, Complex.mul_re]
    rw [Complex.add_re, h1, h2]
    have h3 : (x a).re * M ≤ ‖x a‖ * M := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Complex.abs_re_le_norm _)) hM
    have h4 : -((x a).im * t a) ≤ ‖x a‖ * |t a| := by
      calc -((x a).im * t a) ≤ |(x a).im * t a| := neg_le_abs _
        _ = |(x a).im| * |t a| := abs_mul _ _
        _ ≤ ‖x a‖ * |t a| := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)
    linarith

theorem rpow_bound (K₁ P C y : ℝ) (hy : 0 ≤ y) :
    K₁ * (P * (2 + y)) ^ C ≤ |K₁| * Real.exp (|C| * (|Real.log P| + 1)) * Real.exp (|C| * y) := by
  have hlog : |Real.log (P * (2 + y))| ≤ |Real.log P| + 1 + y := by
    have h2 : 0 < 2 + y := by linarith
    have hl2 : |Real.log (2 + y)| ≤ 1 + y := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      linarith [Real.log_le_sub_one_of_pos h2]
    by_cases hP : P = 0
    · simp [hP]; positivity
    · rw [Real.log_mul hP h2.ne']
      linarith [abs_add_le (Real.log P) (Real.log (2 + y))]
  calc K₁ * (P * (2 + y)) ^ C ≤ |K₁| * |(P * (2 + y)) ^ C| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |K₁| * Real.exp (|C| * (|Real.log P| + 1 + y)) := by
        refine mul_le_mul_of_nonneg_left ((Real.abs_rpow_le_exp_log_mul _ _).trans (Real.exp_le_exp.2 ?_)) (abs_nonneg _)
        calc Real.log (P * (2 + y)) * C ≤ |Real.log (P * (2 + y)) * C| := le_abs_self _
          _ = |C| * |Real.log (P * (2 + y))| := by rw [abs_mul, mul_comm]
          _ ≤ |C| * (|Real.log P| + 1 + y) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem quad_bound (β y : ℝ) : β * |y| - y ^ 2 ≤ β ^ 2 / 4 := by
  nlinarith [sq_nonneg (|y| - β / 2), sq_abs y]

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem primeNorm_pos₂ {B : Places} (hPl : B.HasBoundedNormMultiplicity) (p : B.P) : 0 < nm p := by
  unfold nm
  exact pow_pos (lt_of_lt_of_le (by norm_num) (hPl.1 _)) _

theorem sh_line_norm {B : Places} (hPl : B.HasBoundedNormMultiplicity) (a : B.P → ℂ) (M : ℝ) {m : ℕ} (t : Fin m → ℝ) (b : Fin m)
    (p : B.P) : ‖sh a (line M t b) p‖ = ‖a p‖ * ((nm p : ℕ) : ℝ) ^ (-M) := by
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (primeNorm_pos₂ hPl p)]
  congr 2
  simp [line]

theorem leftSideIntegrand_int (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → Form k) (M : ℝ) (hM : 1 < M) (x : Fin m → ℂ) (Ω : ConfigurationMeasure k) (hPl : (base T).toPlaces.HasBoundedNormMultiplicity)
    (Kd0 : ℝ) (hK0 : 0 ≤ Kd0) (hK : ∀ a p, ‖(W0 T Tw n gc).dat (π a) p‖ ≤ Kd0)
    (g : Fin m → Fin m → ℂ → ℂ) (hg : ∀ a b, IsEntireRankinSelbergExtension (W0 T Tw n gc) (π a) (π b) (g a b))
    (Kd : Fin m → Fin m → ℝ) (Cabs : ℝ) (hC : 0 ≤ Cabs)
    (hgb : ∀ a b (y : ℝ), ‖g a b (y * I)‖ ≤ Kd a b * Real.exp (Cabs * |y|)) :
    Integrable (fun t => LeftSideIntegrand T Tw n gc π M x t * Ω.d π t) (Ω.ν π) := by
  have := (Ω.fin m π).1
  set W := W0 T Tw n gc with hW
  have hdez : ∀ a b, DEz W (π a) (π b) = g a b := fun a b => entireRankinSelberg_eq_of_isEntireExtension W _ _ _ (hg a b)
  have hdiff : ∀ (t : Fin m → ℝ) a b, line M t a - line M t b = ((t a - t b : ℝ) : ℂ) * I := by
    intro t a b; simp only [line]; push_cast; ring
  set A : (Fin m → ℝ) → (base T).P → ℂ := fun t => ∑ b, sh (W.dat (π b)) (line M t b) with hAdef
  set u : (base T).P → ℝ := fun p => (m * Kd0 + (m * Kd0) ^ 2) * ((nm p : ℕ) : ℝ) ^ (-M) with hu
  have hnm1 : ∀ p : (base T).P, ((nm p : ℕ) : ℝ) ^ (-M) ≤ 1 := fun p =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primeNorm_pos₂ hPl p) (by linarith)
  have hnm0 : ∀ p : (base T).P, 0 ≤ ((nm p : ℕ) : ℝ) ^ (-M) := fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsu : Summable u := (summable_primeNorm_rpow_neg hPl hM).mul_left _
  have hA1 : ∀ t p, ‖A t p‖ ≤ m * Kd0 * ((nm p : ℕ) : ℝ) ^ (-M) := by
    intro t p
    simp only [hAdef, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖sh (W.dat (π b)) (line M t b) p‖ ≤ ∑ _b : Fin m, Kd0 * ((nm p : ℕ) : ℝ) ^ (-M) :=
          Finset.sum_le_sum fun b _ => by
            rw [sh_line_norm hPl]; exact mul_le_mul_of_nonneg_right (hK b p) (hnm0 p)
      _ = _ := by simp [Finset.sum_const]; ring
  have hu1 : ∀ t p, ‖A t p‖ ≤ u p := fun t p => (hA1 t p).trans (by
    simp only [hu]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((m : ℝ) * Kd0)]) (hnm0 p))
  have hu2 : ∀ t p, ‖A t p * A t (bar p)‖ ≤ u p := by
    intro t p
    rw [norm_mul]
    have hb : ‖A t (bar p)‖ ≤ m * Kd0 := (hA1 t _).trans (by
      have := hnm1 (bar p); have h0 : 0 ≤ (m : ℝ) * Kd0 := by positivity
      nlinarith)
    have h0 : 0 ≤ (m : ℝ) * Kd0 := by positivity
    calc ‖A t p‖ * ‖A t (bar p)‖ ≤ (m * Kd0 * ((nm p : ℕ) : ℝ) ^ (-M)) * (m * Kd0) :=
          mul_le_mul (hA1 t p) hb (norm_nonneg _) (by positivity)
      _ ≤ u p := by simp only [hu]; nlinarith [hnm0 p]
  have hApm : ∀ t, ‖(Apm (-1) (A t))⁻¹‖ ≤ Real.exp (2 * ∑' p, u p) := fun t =>
    norm_inv_asaiProduct_neg_le_exp_two_mul_tsum (A t) u hsu (hu1 t) (hu2 t)
  set Dm : Fin m → Fin m → ℝ := fun a b => max (Kd a b) 1 with hDm
  have hP2 : ∀ t : Fin m → ℝ, ‖∏ a, ∏ b, (if a ≠ b then DEz W (π a) (π b) (line M t a - line M t b) else 1)‖ ≤
      (∏ a, ∏ b, Dm a b) * Real.exp (Cabs * ∑ a, ∑ b, (|t a| + |t b|)) := by
    intro t
    rw [Complex.norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
    rw [Complex.norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => ?_
    have hD1 : 1 ≤ Dm a b := le_max_right _ _
    have he : 1 ≤ Real.exp (Cabs * (|t a| + |t b|)) := Real.one_le_exp (by positivity)
    split_ifs with hab
    · rw [hdez, hdiff]
      refine (hgb a b _).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith))
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) hC
    · simp only [norm_one]; nlinarith
  set s : (Fin m → ℝ) → ℝ := fun t => ∑ a, |t a| with hs
  have e1 : ∀ t : Fin m → ℝ, ∑ a : Fin m, ∑ b : Fin m, (2 * M + |t a| + |t b|) = m * m * (2 * M) + 2 * m * s t := by
    intro t
    simp only [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have e2 : ∀ t : Fin m → ℝ, ∑ a : Fin m, ∑ b : Fin m, (|t a| + |t b|) = 2 * m * s t := by
    intro t
    simp only [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  set X₀ := ∑ a, ‖x a‖ with hX₀
  have hxa : ∀ a, ‖x a‖ ≤ X₀ := fun a => Finset.single_le_sum (f := fun a => ‖x a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  set β := 2 * m + 2 * m * Cabs + X₀ with hβ
  have e3 : ∀ t : Fin m → ℝ, ∑ a, (M ^ 2 + ‖x a‖ * M + ‖x a‖ * |t a| - t a ^ 2) + 2 * m * s t + Cabs * (2 * m * s t) ≤
      ∑ a, (M ^ 2 + ‖x a‖ * M) + ∑ a : Fin m, β ^ 2 / 4 := by
    intro t
    have h1 : ∑ a, (M ^ 2 + ‖x a‖ * M + ‖x a‖ * |t a| - t a ^ 2) + 2 * m * s t + Cabs * (2 * m * s t) =
        ∑ a, (M ^ 2 + ‖x a‖ * M) + ∑ a, ((2 * m + 2 * m * Cabs + ‖x a‖) * |t a| - t a ^ 2) := by
      simp only [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1]
    have hs2 : ∑ a, ((2 * m + 2 * m * Cabs + ‖x a‖) * |t a| - t a ^ 2) ≤ ∑ a : Fin m, β ^ 2 / 4 :=
      Finset.sum_le_sum fun a _ => by
        have := quad_bound β (t a)
        have h2 : (2 * m + 2 * m * Cabs + ‖x a‖) * |t a| ≤ β * |t a| :=
          mul_le_mul_of_nonneg_right (by rw [hβ]; linarith [hxa a]) (abs_nonneg _)
        linarith
    linarith
  set Ctot := Real.exp (m * m * (2 * M) + (∑ a, (M ^ 2 + ‖x a‖ * M) + ∑ a : Fin m, β ^ 2 / 4)) *
    ‖∏ a, (W.Res (π a) : ℂ)‖ * (∏ a, ∏ b, Dm a b) * Real.exp (2 * ∑' p, u p) with hCtot
  have hDp : 0 ≤ ∏ a, ∏ b, Dm a b := Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ =>
    le_trans zero_le_one (le_max_right _ _)
  have hbound : ∀ t, ‖LeftSideIntegrand T Tw n gc π M x t‖ ≤ Ctot := by
    intro t
    have hg0 := g0_bound x M (by linarith) t
    rw [e1 t] at hg0
    have hD := hP2 t
    rw [e2 t] at hD
    have hA := hApm t
    have hexp : Real.exp (m * m * (2 * M) + 2 * m * s t + ∑ a, (M ^ 2 + ‖x a‖ * M + ‖x a‖ * |t a| - t a ^ 2)) *
        Real.exp (Cabs * (2 * m * s t)) ≤
        Real.exp (m * m * (2 * M) + (∑ a, (M ^ 2 + ‖x a‖ * M) + ∑ a : Fin m, β ^ 2 / 4)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [e3 t])
    have step : ‖g0 x (line M t)‖ * ‖∏ a, (W.Res (π a) : ℂ)‖ *
        ‖∏ a, ∏ b, (if a ≠ b then DEz W (π a) (π b) (line M t a - line M t b) else 1)‖ *
        ‖(Apm (-1) (A t))⁻¹‖ ≤ Ctot := by
      calc _ ≤ Real.exp (m * m * (2 * M) + 2 * m * s t + ∑ a, (M ^ 2 + ‖x a‖ * M + ‖x a‖ * |t a| - t a ^ 2)) *
            ‖∏ a, (W.Res (π a) : ℂ)‖ * ((∏ a, ∏ b, Dm a b) * Real.exp (Cabs * (2 * m * s t))) *
            Real.exp (2 * ∑' p, u p) := by gcongr
        _ = (Real.exp (m * m * (2 * M) + 2 * m * s t + ∑ a, (M ^ 2 + ‖x a‖ * M + ‖x a‖ * |t a| - t a ^ 2)) *
            Real.exp (Cabs * (2 * m * s t))) * ‖∏ a, (W.Res (π a) : ℂ)‖ * (∏ a, ∏ b, Dm a b) *
            Real.exp (2 * ∑' p, u p) := by ring
        _ ≤ Ctot := by rw [hCtot]; gcongr
    simp only [LeftSideIntegrand]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
    exact step
  have hcA : ∀ p, Continuous fun t => A t p := by
    intro p
    simp only [hAdef, Finset.sum_apply]
    refine continuous_finsetSum _ fun b _ => ?_
    unfold sh
    refine continuous_const.mul (Continuous.const_cpow ?_ (Or.inl (by exact_mod_cast (primeNorm_pos₂ hPl p).ne')))
    unfold line; fun_prop
  have hmu : ∀ (p : (base T).P) (z : ℂ), ‖mu p * z / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖z‖ := by
    intro p z
    rw [norm_div, norm_mul]
    have hm : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp
    have hd : (1 : ℝ) ≤ ‖(Real.sqrt (deg p) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.one_le_sqrt.2 (by simp only [deg]; exact Nat.one_le_cast.2 p.1.2.2.pos)
    calc ‖mu p‖ * ‖z‖ / ‖(Real.sqrt (deg p) : ℂ)‖ ≤ ‖mu p‖ * ‖z‖ := div_le_self (by positivity) hd
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ = ‖z‖ := one_mul _
  have ht1 : Continuous fun t => ∑' p, mu p * A t p / (Real.sqrt (deg p) : ℂ) :=
    continuous_tsum (fun p => (continuous_const.mul (hcA p)).div_const _) hsu
      (fun p t => (hmu p _).trans (hu1 t p))
  have ht2 : Continuous fun t => pr (A t) (A t) := by
    unfold pr
    exact continuous_tsum (fun p => (hcA p).mul (hcA (bar p))) hsu (fun p t => hu2 t p)
  have hc4 : Continuous fun t => Apm (-1) (A t) := by
    unfold Apm
    exact Complex.continuous_exp.comp ((continuous_const.mul ht1).add (ht2.div_const 2))
  have hc1 : Continuous fun t : Fin m → ℝ => g0 x (line M t) := by
    unfold g0 line
    exact (continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => by split_ifs <;> fun_prop).mul
      (by fun_prop)
  have hc3 : Continuous fun t : Fin m → ℝ =>
      ∏ a, ∏ b, (if a ≠ b then DEz W (π a) (π b) (line M t a - line M t b) else 1) :=
    continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => by
      split_ifs
      · simp only [hdez, hdiff]
        exact (hg a b).1.continuous.comp (by fun_prop)
      · exact continuous_const
  have hcont : Continuous fun t => LeftSideIntegrand T Tw n gc π M x t := by
    simp only [LeftSideIntegrand]
    exact ((hc1.mul continuous_const).mul hc3).div hc4 fun t => by unfold Apm; exact Complex.exp_ne_zero _
  exact (Integrable.of_bound hcont.aestronglyMeasurable Ctot (Eventually.of_forall hbound)).mul_bdd
    (Ω.fin m π).2.1.aestronglyMeasurable (Eventually.of_forall (Ω.fin m π).2.2)

theorem leftSideIntegrable_holds : LeftSideIntegrable := by
  intro hA R r hr hP k _ _ k' L K _ _ hS T gc hk η hη C
  obtain ⟨Cd, hCd⟩ := hA.l1 k k' L K hS T gc hk (r + 1)
  obtain ⟨Kb, hKb⟩ := (hA.b41 k k' L K hS T gc hk).1 (r + 1)
  refine ⟨0, fun n _ O => ⟨2, fun M₀ hM₀ => ⟨0, fun Tw hN hg hne G hsp hL M Ω hM1 hM2 hL74 c x => ?_⟩⟩⟩
  obtain ⟨K₁, hK₁⟩ := hCd Tw n 1 le_rfl
  have hrk : ∀ a, (base T).rank (c.2.1 a) ≤ r + 1 := fun a => by
    have h1 := Finset.single_le_sum (f := fun a => (base T).rank (c.2.1 a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
    exact h1.trans_eq c.2.2
  choose g hg hgb using fun a b => hK₁ (c.2.1 a) (c.2.1 b) (hrk a) (hrk b)
  refine leftSideIntegrand_int T Tw n gc c.2.1 M (by linarith) x Ω (hA.pl k) (max Kb 0) (le_max_right _ _) ?_ g hg
    (fun a b => |K₁| * Real.exp (|Cd * 1| * (|Real.log ((base T).cond (c.2.1 a) * (base T).cond (c.2.1 b))| + 1)))
    |Cd * 1| (abs_nonneg _) ?_
  · intro a p
    have h := hKb (c.2.1 a) p (hrk a)
    have hth : 0 ≤ th (r + 1) := by unfold th; positivity
    have hv1 : ((nm p : ℕ) : ℝ) ^ (-th (r + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primeNorm_pos₂ (hA.pl k) p) (by linarith)
    have hv0 : 0 ≤ ((nm p : ℕ) : ℝ) ^ (-th (r + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : ‖(base T).dat (c.2.1 a) p‖ ≤ max Kb 0 :=
      h.trans ((mul_le_mul_of_nonneg_right (le_max_left Kb 0) hv0).trans
        (mul_le_of_le_one_right (le_max_right _ _) hv1))
    unfold TowerWithFamilies.dat off
    split_ifs
    · simp
    · exact h2
  · intro a b y
    have h := hgb a b ((y : ℂ) * I) (by simp) (by simp)
    have hy : ‖(y : ℂ) * I‖ = |y| := by simp
    rw [hy] at h
    exact h.trans (rpow_bound K₁ ((base T).cond (c.2.1 a) * (base T).cond (c.2.1 b)) (Cd * 1) |y| (abs_nonneg _))
end ArtinGaloisProofs.MatchedResidueSum
