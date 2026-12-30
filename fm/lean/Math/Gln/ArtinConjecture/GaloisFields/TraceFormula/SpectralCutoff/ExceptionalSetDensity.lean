import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.PairFactor
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

theorem sum_configurations_product_weight_le {B : Base} (r R : ℕ) (hr : r ≤ R) (g : B.Form → ℝ≥0∞) (I₀ : ℝ≥0∞) (K' : ℝ≥0∞) :
    ∑' c : Cf B r, K' * (∏ a, g (c.2.1 a)) * I₀ ^ (c.1 : ℕ) ≤
      K' * ∑ m ∈ Finset.range (R + 1), (I₀ * ∑' x, g x) ^ m := by
  rw [ENNReal.tsum_sigma']
  calc ∑' (m : Fin (r + 1)) (x : {π : Fin m → B.Form // ∑ a, B.rank (π a) = r}), K' * (∏ a, g (x.1 a)) * I₀ ^ (m : ℕ)
      ≤ ∑' (m : Fin (r + 1)), ∑' π : Fin m → B.Form, K' * (∏ a, g (π a)) * I₀ ^ (m : ℕ) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun π : Fin m → B.Form => K' * (∏ a, g (π a)) * I₀ ^ (m : ℕ))
    _ = ∑' (m : Fin (r + 1)), K' * (I₀ * ∑' x, g x) ^ (m : ℕ) := by
        refine tsum_congr fun m => ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_pi_prod g m, mul_pow]; ring
    _ = K' * ∑ m ∈ Finset.range (r + 1), (I₀ * ∑' x, g x) ^ m := by
        rw [tsum_fintype, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m => (I₀ * ∑' x, g x) ^ m)]
    _ ≤ _ := by
        gcongr

theorem cfg_int {m : ℕ} (d : (Fin m → ℝ) → ℂ) (cd : Fin m → ℝ) (Cf' : (Fin m → ℝ) → ℝ) (H K' Q₀ : ℝ)
    (hQ : 1 < Q₀) (hK' : 0 ≤ K') (hc : ∀ a, 0 ≤ cd a)
    (hpt : ∀ t, H ≤ Cf' t → ‖d t‖ ≤ K' * (∏ a, cd a ^ (-Q₀)) * ∏ a, (1 + |t a|) ^ (-Q₀)) :
    ∫⁻ t, {t | H ≤ Cf' t}.indicator (fun t => ENNReal.ofReal ‖d t‖) t ≤
      ENNReal.ofReal K' * (∏ a, ENNReal.ofReal (cd a ^ (-Q₀))) *
        (ENNReal.ofReal (∫ x : ℝ, (1 + |x|) ^ (-Q₀))) ^ m := by
  have hpt' : ∀ t, {t | H ≤ Cf' t}.indicator (fun t => ENNReal.ofReal ‖d t‖) t ≤
      (ENNReal.ofReal K' * ∏ a, ENNReal.ofReal (cd a ^ (-Q₀))) * ∏ a, ENNReal.ofReal ((1 + |t a|) ^ (-Q₀)) := by
    intro t
    by_cases ht : H ≤ Cf' t
    · rw [Set.indicator_of_mem (show t ∈ {t | H ≤ Cf' t} from ht)]
      refine (ENNReal.ofReal_le_ofReal (hpt t ht)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (mul_nonneg hK' (Finset.prod_nonneg fun a _ => Real.rpow_nonneg (hc a) _)),
        ENNReal.ofReal_mul hK',
        ENNReal.ofReal_prod_of_nonneg (fun a _ => Real.rpow_nonneg (hc a) _),
        ENNReal.ofReal_prod_of_nonneg (fun a _ => by positivity)]
    · rw [Set.indicator_of_notMem (show t ∉ {t | H ≤ Cf' t} from ht)]; exact bot_le
  refine (lintegral_mono hpt').trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun a _ => ENNReal.ofReal_ne_top)), lint_prod Q₀ hQ m]

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

set_option maxHeartbeats 800000 in
theorem dn_bad (R : ℕ) (hR : 1 ≤ R) (i : ArtinGalois.PW.Fam Tw) (κ Kw Ke Kb CA C4 CL KL : ℝ) (hκ : 0 < κ) (hKe : 0 ≤ Ke)
    (hKb : 0 < Kb)
    (hWt : ∀ (π : (ArtinGalois.PW.base T).Form) (s : ℂ), (ArtinGalois.PW.base T).rank π ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 →
      ‖eps Tw i π s * gam Tw π s‖ ≤ Kw * max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π)
        (((ArtinGalois.PW.base T).cond π * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * s.re)))
    (hA42 : ∀ (c : ℤˣ) (π : (ArtinGalois.PW.base T).Form), (ArtinGalois.PW.base T).rank π ≤ R → ∀ z : ℂ,
      -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re → z.re ≤ 1 →
      ‖AsC (W0 T Tw n gc) c π (z / 2)‖ ≤ Ke * ‖z + 1‖ * ((ArtinGalois.PW.base T).cond π * (1 + ‖z‖)) ^ (CA * max (-z.re) 0 + 1))
    (hbr : ∀ π π' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π ≤ R → (ArtinGalois.PW.base T).rank π' ≤ R → ∀ t : ℝ,
      Kb * ((ArtinGalois.PW.base T).cond π * (ArtinGalois.PW.base T).cond π' * (1 + |t|)) ^ (-C4) ≤ ‖(W0 T Tw n gc).DD π π' (t * I)‖)
    (hL1 : ∀ π π' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π ≤ R → (ArtinGalois.PW.base T).rank π' ≤ R →
      ∃ g, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖g z‖ ≤ KL * ((ArtinGalois.PW.base T).cond π * (ArtinGalois.PW.base T).cond π' * (2 + ‖z‖)) ^ (CL * 1))
    (hstar : ∀ π, (ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm π) = (ArtinGalois.PW.base T).rank π ∧
      (ArtinGalois.PW.base T).cond (ArtinGalois.PW.conjugateDualForm π) = (ArtinGalois.PW.base T).cond π)
    (hrk : ∀ π, 1 ≤ (ArtinGalois.PW.base T).rank π ∧ 1 ≤ (ArtinGalois.PW.base T).cond π)
    (Ko Kp P₀ P₁ P₂ q Q₀ H : ℝ)
    (hKo : Ko = |Kw| * Ke ^ 2 * Kb⁻¹ * (th R / 20)⁻¹ ^ 2 * 3 ^ (κ * Tw.N * (th R / 20)))
    (hKp : Kp = (|KL| * (1 + (2 * (th R / 20))⁻¹)) ^ 2 * Kb⁻¹ ^ 2)
    (hP₀ : P₀ = |CA| * (2 * (th R / 20)) + 1 + 3 + 2 * |C4|) (hP₁ : P₁ = 2 * |CL| + 2 * |C4|)
    (hP₂ : P₂ = P₀ + 2 * P₁ * (R : ℝ) ^ 2) (hq : q = κ * Tw.N * (th R / 20))
    (hQ0 : 0 ≤ Q₀) (he : 2 * Q₀ ≤ q - P₂) (hH : 0 < H)
    {m : ℕ} (hm : m ≤ R) (π : Fin m → (ArtinGalois.PW.base T).Form) (hπ : ∀ a, (ArtinGalois.PW.base T).rank (π a) ≤ R)
    (t : Fin m → ℝ) (hbad : H ≤ Cc π t) :
    ‖dn T Tw n gc (th R / 20) i π t‖ ≤
      ((max 1 Ko) ^ R * (max 1 Kp) ^ (R * R) * H ^ (-((q - P₂) / 2))) *
        (∏ a, (ArtinGalois.PW.base T).cond (π a) ^ (-Q₀)) * ∏ a, (1 + |t a|) ^ (-Q₀) := by
  set v : Fin m → ℝ := fun a => 3 * ((ArtinGalois.PW.base T).cond (π a) * (1 + |t a|)) with hv
  set u : Fin m → ℝ := fun a => (ArtinGalois.PW.base T).cond (π a) * (1 + |t a|) with hu
  have hu1 : ∀ a, 1 ≤ u a := fun a => by
    simp only [hu]; nlinarith [(hrk (π a)).2, abs_nonneg (t a)]
  have hvu : ∀ a, u a ≤ v a := fun a => by simp only [hu, hv]; linarith [hu1 a]
  have hv1 : ∀ a, 1 ≤ v a := fun a => (hu1 a).trans (hvu a)
  have hP₁0 : 0 ≤ P₁ := by rw [hP₁]; positivity
  have hKo0 : 0 ≤ Ko := by rw [hKo]; positivity
  have hw : ∀ a, ‖om T Tw n gc i (π a) (line (th R / 20) t a)‖ ≤ Ko * v a ^ P₀ * v a ^ (-q) := by
    intro a
    have := weight_bound_on_line T Tw n gc R hR i κ Kw Ke Kb CA C4 hκ hKe hKb hWt hA42 hbr hstar (fun π => (hrk π).2) (π a) (hπ a) (t a)
    rw [hKo, hP₀, hq]; exact this
  have hp : ∀ a b, a < b → ‖(W0 T Tw n gc).pf 0 (π a, line (th R / 20) t a) (π b, line (th R / 20) t b)‖ ≤
      Kp * (v a * v b) ^ P₁ := by
    intro a b _
    have := pair_factor_bound_on_line T Tw n gc R hR CL KL Kb C4 hKb hL1 hbr (fun π => hstar π) hrk (π a) (π b) (hπ a) (hπ b) (t a) (t b)
    rw [hKp, hP₁]; exact this
  have h1 := dn_abs m (fun a => om T Tw n gc i (π a) (line (th R / 20) t a))
    (fun a b => (W0 T Tw n gc).pf 0 (π a, line (th R / 20) t a) (π b, line (th R / 20) t b)) v hv1
    Ko Kp P₀ P₁ q hKo0 hP₁0 hw hp
  have hexp : ∀ a, v a ^ (P₀ + 2 * P₁ * (m : ℝ) ^ 2 - q) ≤ v a ^ (-(q - P₂)) := by
    intro a
    apply Real.rpow_le_rpow_of_exponent_le (hv1 a)
    have : (m : ℝ) ≤ R := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have : (m : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith
    rw [hP₂]; nlinarith
  have hKd : (max 1 Ko) ^ m * (max 1 Kp) ^ (m * m) ≤ (max 1 Ko) ^ R * (max 1 Kp) ^ (R * R) :=
    mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) hm) (pow_le_pow_right₀ (le_max_left _ _) (Nat.mul_le_mul hm hm))
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have h2 : ∏ a, v a ^ (-(q - P₂)) ≤ H ^ (-((q - P₂) / 2)) * ∏ a, u a ^ (-Q₀) :=
    bad_abs v u hu1 hvu H hH hbad (q - P₂) Q₀ he hQ0
  have h3 : ∏ a, u a ^ (-Q₀) = (∏ a, (ArtinGalois.PW.base T).cond (π a) ^ (-Q₀)) * ∏ a, (1 + |t a|) ^ (-Q₀) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [hu]
    exact Real.mul_rpow (by linarith [(hrk (π a)).2]) (by positivity)
  have hvpos : ∀ a, 0 ≤ v a ^ (P₀ + 2 * P₁ * (m : ℝ) ^ 2 - q) := fun a => Real.rpow_nonneg (by linarith [hv1 a]) _
  have hmaxpos : 0 ≤ (max 1 Ko) ^ m * (max 1 Kp) ^ (m * m) :=
    mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hprod : ∏ a, v a ^ (P₀ + 2 * P₁ * (m : ℝ) ^ 2 - q) ≤ ∏ a, v a ^ (-(q - P₂)) :=
    Finset.prod_le_prod₀ (s := Finset.univ) (fun a _ => hvpos a) (fun a _ => hexp a)
  calc ‖dn T Tw n gc (th R / 20) i π t‖
      ≤ (max 1 Ko) ^ m * (max 1 Kp) ^ (m * m) * ∏ a, v a ^ (P₀ + 2 * P₁ * (m : ℝ) ^ 2 - q) := h1
    _ ≤ (max 1 Ko) ^ R * (max 1 Kp) ^ (R * R) * ∏ a, v a ^ (-(q - P₂)) :=
        mul_le_mul hKd hprod (Finset.prod_nonneg fun a _ => hvpos a)
          (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
            (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
    _ ≤ (max 1 Ko) ^ R * (max 1 Kp) ^ (R * R) * (H ^ (-((q - P₂) / 2)) * ∏ a, u a ^ (-Q₀)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
            (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
    _ = _ := by rw [h3]; ring
end

set_option maxHeartbeats 1600000 in
theorem qBad : QBad := by
  intro hH k k' L K _ _ _ _ hS T hb A hA
  have hR1 : 1 ≤ 2 * A + 1 := by omega
  let gc₀ : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants := ⟨0, 0, fun _ => 0, ∅, 0, 0⟩
  obtain ⟨κ, hκ, hWt⟩ := hH.1.wt k k' L K hS T gc₀ hb (2 * A + 1)
  obtain ⟨CA, hA42⟩ := (hH.2 (2 * A + 1) (2 * A + 1) le_rfl k k' L K hS T gc₀ hb).1
  obtain ⟨CL, hL1⟩ := hH.1.l1 k k' L K hS T gc₀ hb (2 * A + 1)
  obtain ⟨A₀, hA4⟩ := hH.1.a4 k k' L K hS T hb
  obtain ⟨C4, hC4, hA4⟩ := hA4 (max A₀ A) (le_max_left _ _)
  have hb41 := (hH.1.b41 k k' L K hS T gc₀ hb).2
  have hstar : ∀ π, (ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm π) = (ArtinGalois.PW.base T).rank π ∧
      (ArtinGalois.PW.base T).cond (ArtinGalois.PW.conjugateDualForm π) = (ArtinGalois.PW.base T).cond π := fun π => ⟨(hb41 π).2.1, (hb41 π).2.2.1⟩
  have hth : 0 < th (2 * A + 1) := by unfold th; positivity
  have hy0 : 0 < th (2 * A + 1) / 20 := by positivity
  set y := th (2 * A + 1) / 20 with hy
  set P₀ := |CA| * (2 * y) + 1 + 3 + 2 * |C4| with hP₀
  set P₁ := 2 * |CL| + 2 * |C4| with hP₁
  set P₂ := P₀ + 2 * P₁ * ((2 * A + 1 : ℕ) : ℝ) ^ 2 with hP₂
  set Q₀ := C4 + 2 with hQ₀
  have hP₂0 : 0 ≤ P₂ := by rw [hP₂, hP₀, hP₁]; positivity
  have hQ00 : 0 ≤ Q₀ := by rw [hQ₀]; linarith
  refine ⟨max 1 (12 * A / (κ * y)), le_max_left _ _, ?_⟩
  intro C₁ hC₁
  refine ⟨Nat.ceil ((2 * P₂ + 4 * Q₀) / (κ * y)) + (2 * A + 1), ?_⟩
  intro n hn Tw hN gc
  have hRN : 2 * A + 1 < Tw.N := by rw [hN]; omega
  set q := κ * Tw.N * y with hqdef
  have hNq : 2 * P₂ + 4 * Q₀ ≤ q := by
    have hc : Nat.ceil ((2 * P₂ + 4 * Q₀) / (κ * y)) ≤ n := by omega
    have h1 : (2 * P₂ + 4 * Q₀) / (κ * y) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hc)
    have hNn : (n : ℝ) ≤ Tw.N := by rw [hN]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have hky : 0 < κ * y := by positivity
    have := mul_le_mul_of_nonneg_left hNn hky.le
    rw [hqdef]; nlinarith
  obtain ⟨Kw, hKw⟩ := (hWt Tw n hN hRN).1
  obtain ⟨Ke, hKe⟩ := hA42 Tw n 1 one_pos
  obtain ⟨KL, hKL⟩ := hL1 Tw n 1 le_rfl
  have hW4 := hA4 1 Tw n gc₀ ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  obtain ⟨Kb, hKb, hbr⟩ := hW4.brumleyBound₂
  obtain ⟨Kc, hcount⟩ := hW4.count
  have hrk := hW4.rank
  have hRR' : 2 * A + 1 ≤ 2 * max A₀ A + 1 := by omega
  have hA42' : ∀ (c : ℤˣ) (π : (ArtinGalois.PW.base T).Form), (ArtinGalois.PW.base T).rank π ≤ 2 * A + 1 → ∀ z : ℂ,
      -1 / (((2 * A + 1 : ℕ) : ℝ) ^ 2 + 1) ≤ z.re → z.re ≤ 1 →
      ‖AsC (W0 T Tw n gc) c π (z / 2)‖ ≤ |Ke| * ‖z + 1‖ *
        ((ArtinGalois.PW.base T).cond π * (1 + ‖z‖)) ^ (CA * max (-z.re) 0 + 1) := by
    intro c π hπ z h1 h2
    have hb : 0 ≤ ((ArtinGalois.PW.base T).cond π * (1 + ‖z‖)) ^ (CA * max (-z.re) 0 + 1) :=
      Real.rpow_nonneg (by nlinarith [(hrk π).2, norm_nonneg z]) _
    exact (hKe c π hπ z h1 h2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) hb)
  have hbr' : ∀ π π' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π ≤ 2 * A + 1 →
      (ArtinGalois.PW.base T).rank π' ≤ 2 * A + 1 → ∀ t : ℝ,
      Kb * ((ArtinGalois.PW.base T).cond π * (ArtinGalois.PW.base T).cond π' * (1 + |t|)) ^ (-C4) ≤
        ‖(W0 T Tw n gc).DD π π' (t * I)‖ :=
    fun π π' h h' t => hbr π π' (le_trans h hRR') (le_trans h' hRR') t
  have hL1' : ∀ π π' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π ≤ 2 * A + 1 →
      (ArtinGalois.PW.base T).rank π' ≤ 2 * A + 1 →
      ∃ g, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖g z‖ ≤ KL * ((ArtinGalois.PW.base T).cond π * (ArtinGalois.PW.base T).cond π' * (2 + ‖z‖)) ^ (CL * 1) :=
    fun π π' h h' => hKL π π' h h'
  set Ko := |Kw| * |Ke| ^ 2 * Kb⁻¹ * y⁻¹ ^ 2 * 3 ^ q with hKo
  set Kp := (|KL| * (1 + (2 * y)⁻¹)) ^ 2 * Kb⁻¹ ^ 2 with hKp
  set Kd := (max 1 Ko) ^ (2 * A + 1) * (max 1 Kp) ^ ((2 * A + 1) * (2 * A + 1)) with hKd
  have hKd0 : 0 ≤ Kd := by
    rw [hKd]; exact mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  set g : (ArtinGalois.PW.base T).Form → ℝ≥0∞ := fun ρ =>
    @ite _ ((ArtinGalois.PW.base T).rank ρ ≤ 2 * max A₀ A + 1) (Classical.propDecidable _)
      (ENNReal.ofReal ((ArtinGalois.PW.base T).cond ρ ^ (-(C4 + 2)))) 0 with hg
  have hS₀ : ∑' x, g x ≠ ⊤ := by
    have h0 := forms_sum_ne_top (fun ρ => (ArtinGalois.PW.base T).cond ρ)
      (fun ρ => (ArtinGalois.PW.base T).rank ρ ≤ 2 * max A₀ A + 1) (fun x => (hrk x).2) Kc C4 (by linarith) hcount
    exact h0
  set I₀ := ENNReal.ofReal (∫ x : ℝ, (1 + |x|) ^ (-Q₀)) with hI₀
  set Z := ∑ m ∈ Finset.range (2 * A + 1 + 1), (I₀ * ∑' x, g x) ^ m with hZdef
  have hZ : Z ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS₀)
  refine ⟨Kd * Z.toReal, 1, ?_⟩
  intro i hTi r hr
  have hC11 : 1 ≤ C₁ := le_trans (le_max_left _ _) hC₁
  set Tt := Tw.T i.1 with hTt
  set H := Tt ^ C₁ with hHdef
  have hH1 : 1 ≤ H := Real.one_le_rpow hTi (by linarith)
  have hH0 : 0 < H := by linarith
  have hrR : r ≤ 2 * A + 1 := (Finset.mem_Icc.1 hr).2
  have he : 2 * Q₀ ≤ q - P₂ := by linarith
  set K' := Kd * H ^ (-((q - P₂) / 2)) with hK'
  have hK'0 : 0 ≤ K' := mul_nonneg hKd0 (Real.rpow_nonneg hH0.le _)
  have hcfg : ∀ c' : Cf (ArtinGalois.PW.base T) r,
      ∫⁻ t, {t | H ≤ Cc c'.2.1 t}.indicator (fun t => ENNReal.ofReal ‖dn T Tw n gc y i c'.2.1 t‖) t ≤
        ENNReal.ofReal K' * (∏ a, g (c'.2.1 a)) * I₀ ^ (c'.1 : ℕ) := by
    intro c'
    have hm : (c'.1 : ℕ) ≤ 2 * A + 1 := le_trans (Nat.lt_succ_iff.1 c'.1.2) hrR
    have hπ : ∀ a, (ArtinGalois.PW.base T).rank (c'.2.1 a) ≤ 2 * A + 1 := fun a => by
      have := Finset.single_le_sum (f := fun b => (ArtinGalois.PW.base T).rank (c'.2.1 b)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)
      rw [c'.2.2] at this; omega
    have h := cfg_int (dn T Tw n gc y i c'.2.1) (fun a => (ArtinGalois.PW.base T).cond (c'.2.1 a)) (Cc c'.2.1) H K' Q₀
      (by rw [hQ₀]; linarith) hK'0 (fun a => by linarith [(hrk (c'.2.1 a)).2])
      (fun t ht => dn_bad T Tw n gc (2 * A + 1) hR1 i κ Kw |Ke| Kb CA C4 CL KL hκ (abs_nonneg _) hKb (hKw i)
        hA42' hbr' hL1' hstar hrk Ko Kp P₀ P₁ P₂ q Q₀ H rfl rfl rfl rfl rfl rfl hQ00 he hH0 hm c'.2.1 hπ t ht)
    refine h.trans (le_of_eq ?_)
    congr 2
    refine Finset.prod_congr rfl fun a _ => ?_
    have hga : g (c'.2.1 a) = ENNReal.ofReal ((ArtinGalois.PW.base T).cond (c'.2.1 a) ^ (-(C4 + 2))) :=
      if_pos (le_trans (hπ a) hRR')
    rw [hga, hQ₀]
  have hsum : ∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, {t | H ≤ Cc c'.2.1 t}.indicator
      (fun t => ENNReal.ofReal ‖dn T Tw n gc y i c'.2.1 t‖) t ≤ ENNReal.ofReal K' * Z :=
    (ENNReal.tsum_le_tsum hcfg).trans (sum_configurations_product_weight_le r (2 * A + 1) hrR g I₀ (ENNReal.ofReal K'))
  refine hsum.trans ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal hZ, ← ENNReal.ofReal_mul hK'0]
  apply ENNReal.ofReal_le_ofReal
  have hC : 12 * (A : ℝ) ≤ C₁ * (κ * y) := by
    have := le_trans (le_max_right _ _) hC₁
    rwa [div_le_iff₀ (by positivity)] at this
  have hN0 : (0 : ℝ) ≤ Tw.N := by positivity
  have hexp : C₁ * (-((q - P₂) / 2)) ≤ (Tw.N : ℝ) * (-(3 * A : ℝ)) := by
    have h1 : q / 4 ≤ (q - P₂) / 2 := by linarith
    have h2 : C₁ * (q / 4) ≤ C₁ * ((q - P₂) / 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 3 * A * (Tw.N : ℝ) ≤ C₁ * (q / 4) := by
      rw [hqdef]
      have := mul_le_mul_of_nonneg_right hC hN0
      nlinarith
    nlinarith
  have hX : Tw.X i.1 = Tt ^ (Tw.N : ℝ) := by
    show Tw.T i.1 ^ Tw.N = _; rw [Real.rpow_natCast]
  have hTt0 : 0 ≤ Tt := by linarith
  have hHX : H ^ (-((q - P₂) / 2)) ≤ Tw.X i.1 ^ (-(3 * A : ℝ)) := by
    rw [hX, hHdef, ← Real.rpow_mul hTt0, ← Real.rpow_mul hTt0]
    exact Real.rpow_le_rpow_of_exponent_le hTi hexp
  have hZ0 : 0 ≤ Z.toReal := ENNReal.toReal_nonneg
  calc K' * Z.toReal = Kd * Z.toReal * H ^ (-((q - P₂) / 2)) := by rw [hK']; ring
    _ ≤ Kd * Z.toReal * Tw.X i.1 ^ (-(3 * A : ℝ)) := mul_le_mul_of_nonneg_left hHX (mul_nonneg hKd0 hZ0)
end ArtinGaloisProofs.a12_fin5z
