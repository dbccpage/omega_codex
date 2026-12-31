import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PoleDivisibility

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem le_zpow_sub_of_mul_zpow_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x : Γ} (h0 : γ ≠ 0)
    {M N : ℤ} (h : x * γ ^ N ≤ γ ^ M) : x ≤ γ ^ (M - N) := by
  have e : x = x * γ ^ N * γ ^ (-N) := by
    rw [mul_assoc, ← zpow_add₀ h0, add_neg_cancel, zpow_zero, mul_one]
  rw [e, sub_eq_add_neg, zpow_add₀ h0]
  gcongr

theorem mul_zpow_le_one_of_le_zpow_neg {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x : Γ} (h0 : γ ≠ 0)
    {N : ℤ} (h : x ≤ γ ^ (-N)) : x * γ ^ N ≤ 1 := by
  have : x * γ ^ N ≤ γ ^ (-N) * γ ^ N := by gcongr
  rwa [← zpow_add₀ h0, neg_add_cancel, zpow_zero] at this

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exactFormPole_big [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) {B : HDiv k F} (hB : IsReducedNonspecial g B)
    {h : F} (hform : FormIn ((p : ℤ) • B) (dd (k := k) h)) {E : HDiv k F} (hE : ∀ W, 0 ≤ E W)
    (hin : ∀ W t', IsUnif W t' → W.1.valuation h ≤ W.1.valuation t' ^ (-((p : ℤ) * B W + E W)))
    (V : HPlace k F) (hV : 0 < E V) {t : F} (ht : IsUnif V t) {φ : F →ₐ[k] LaurentSeries k}
    (hφ : IsLaurentExpansionAt V t φ) {N : ℤ} (hN : N = (p : ℤ) * B V + E V)
    (ha : (φ (h * t ^ N)).coeff 0 ≠ 0) :
    ∃ h' : F, dd (k := k) h' = dd (k := k) h ∧
      V.1.valuation h' ≤ V.1.valuation t ^ (1 - N) ∧
      ∀ W, W ≠ V → ∀ t', IsUnif W t' →
        W.1.valuation h' ≤ W.1.valuation t' ^ (-((p : ℤ) * B W + E W)) := by
  classical
  have hCF : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hvh : V.1.valuation h ≤ V.1.valuation t ^ (-N) := by rw [hN]; exact hin V t ht
  have hvr : V.1.valuation (h * t ^ N) ≤ 1 := by
    rw [map_mul, map_zpow₀]; exact mul_zpow_le_one_of_le_zpow_neg ht0 hvh
  have hres_r := valuation_sub_coeff_zero_lt_one hφ hvr
  have hXN : φ (t ^ N) = HahnSeries.single N (1 : k) := by
    rw [map_zpow₀, hφ.2.1, LaurentSeriesX, hahnSeries_single_one_zpow]
  have ha' : (φ h).coeff (-N) ≠ 0 := by
    intro h0; apply ha
    rw [map_mul, hXN, show (0 : ℤ) = -N + N by ring, HahnSeries.coeff_mul_single_add, h0, zero_mul]
  have hM : (p : ℤ) * B V < N := by rw [hN]; linarith
  have hform' : ∃ g : F, dd (k := k) h = g • dd (k := k) t ∧
      V.1.valuation g ≤ V.1.valuation t ^ (-((p : ℤ) * B V)) := by
    obtain ⟨g0, h1, h2⟩ := hform V t ht
    refine ⟨g0, h1, ?_⟩
    simpa [Finsupp.smul_apply] using h2
  obtain ⟨m, hm⟩ := char_dvd_poleOrder_of_exact_form p hF hφ hform' hM ha'
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hmB : B V < m := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hp0.le
    linarith
  obtain ⟨w, hw1, hw0⟩ := exists_exact_pole_order_of_nonspecial hF hg hB V (m - B V) (by linarith)
  have hw1V : V.1.valuation w ≤ V.1.valuation t ^ (-m) := by
    have := hw1 V t ht; simpa using this
  have hwW : ∀ W, W ≠ V → ∀ t', IsUnif W t' → W.1.valuation w ≤ W.1.valuation t' ^ (-(B W)) := by
    intro W hW t' ht'
    have := hw1 W t' ht'; simpa [Finsupp.single_apply, Ne.symm hW] using this
  have hvy0 : V.1.valuation (w * t ^ m) ≤ 1 := by
    rw [map_mul, map_zpow₀]; exact mul_zpow_le_one_of_le_zpow_neg ht0 hw1V
  have hc : (φ (w * t ^ m)).coeff 0 ≠ 0 := by
    intro hc0
    apply hw0
    have hres := valuation_sub_coeff_zero_lt_one hφ hvy0
    rw [hc0, map_zero, sub_zero] at hres
    have h3 : V.1.valuation w * V.1.valuation t ^ m ≤ V.1.valuation t ^ (1 : ℤ) := by
      rw [zpow_one, ← map_zpow₀, ← map_mul]; exact ht.2 _ hres
    have h4 := le_zpow_sub_of_mul_zpow_le ht0 h3
    intro W t' ht'
    by_cases hW : W = V
    · subst hW
      rw [valuation_eq_of_isUnif₉ ht' ht]
      convert h4 using 2
      simp
      ring
    · have := hwW W hW t' ht'
      simpa [Finsupp.single_apply, Ne.symm hW] using this
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((φ (h * t ^ N)).coeff 0 / (φ (w * t ^ m)).coeff 0 ^ p) hp.out.pos
  refine ⟨h - (algebraMap k F μ * w) ^ p, ?_, ?_, ?_⟩
  · have h0 : dd (k := k) ((algebraMap k F μ * w) ^ p) = 0 := by
      show KaehlerDifferential.D k F _ = 0
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
    show KaehlerDifferential.D k F _ = KaehlerDifferential.D k F _
    rw [map_sub]
    rw [show KaehlerDifferential.D k F ((algebraMap k F μ * w) ^ p) = 0 from h0, sub_zero]
  · have hvy : V.1.valuation (algebraMap k F μ * (w * t ^ m)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' ((V.1.valuation_le_one_iff _).2 (V.2.1 μ)) hvy0
    have hcy : (φ (algebraMap k F μ * (w * t ^ m))).coeff 0 = μ * (φ (w * t ^ m)).coeff 0 := by
      rw [map_mul, AlgHom.commutes, laurentSeries_coeff_algebraMap_mul]
    have hres_y := valuation_sub_coeff_zero_lt_one hφ hvy
    rw [hcy] at hres_y
    have hpow : (algebraMap k F μ * (w * t ^ m)) ^ p - algebraMap k F ((φ (h * t ^ N)).coeff 0) =
        (algebraMap k F μ * (w * t ^ m) - algebraMap k F (μ * (φ (w * t ^ m)).coeff 0)) ^ p := by
      rw [sub_pow_char, ← map_pow (algebraMap k F) (μ * (φ (w * t ^ m)).coeff 0),
        mul_pow μ ((φ (w * t ^ m)).coeff 0) p, hμ, div_mul_cancel₀ _ (pow_ne_zero _ hc)]
    have hvs : V.1.valuation ((algebraMap k F μ * (w * t ^ m)) ^ p -
        algebraMap k F ((φ (h * t ^ N)).coeff 0)) < 1 := by
      rw [hpow, map_pow]; exact pow_lt_one₀ zero_le hres_y hp.out.ne_zero
    have htm : (t ^ m) ^ p = t ^ N := by
      rw [hm, ← zpow_natCast, ← zpow_mul, mul_comm]
    have hyp : (algebraMap k F μ * (w * t ^ m)) ^ p = (algebraMap k F μ * w) ^ p * t ^ N := by
      rw [← mul_assoc, mul_pow, htm]
    have hdiff : (h - (algebraMap k F μ * w) ^ p) * t ^ N =
        (h * t ^ N - algebraMap k F ((φ (h * t ^ N)).coeff 0)) -
          ((algebraMap k F μ * (w * t ^ m)) ^ p - algebraMap k F ((φ (h * t ^ N)).coeff 0)) := by
      rw [hyp]; ring
    have hlt : V.1.valuation ((h - (algebraMap k F μ * w) ^ p) * t ^ N) < 1 := by
      rw [hdiff]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hres_r hvs)
    have h3 : V.1.valuation (h - (algebraMap k F μ * w) ^ p) * V.1.valuation t ^ N ≤
        V.1.valuation t ^ (1 : ℤ) := by
      rw [zpow_one, ← map_zpow₀, ← map_mul]; exact ht.2 _ hlt
    exact le_zpow_sub_of_mul_zpow_le ht0 h3
  · intro W hW t' ht'
    have hvμ : W.1.valuation (algebraMap k F μ) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 μ)
    have hq : W.1.valuation ((algebraMap k F μ * w) ^ p) ≤
        W.1.valuation t' ^ (-((p : ℤ) * B W + E W)) := by
      rw [map_pow, map_mul]
      calc (W.1.valuation (algebraMap k F μ) * W.1.valuation w) ^ p
          ≤ (W.1.valuation t' ^ (-(B W))) ^ p :=
            pow_le_pow_left₀ zero_le ((mul_le_of_le_one_left' hvμ).trans (hwW W hW t' ht')) p
        _ = W.1.valuation t' ^ (-((p : ℤ) * B W)) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
        _ ≤ _ := valuation_uniformizer_zpow_le_of_le ht' (by linarith [hE W])
    exact (Valuation.map_sub _ _ _).trans (max_le (hin W t' ht') hq)

end G
end PadicSections
