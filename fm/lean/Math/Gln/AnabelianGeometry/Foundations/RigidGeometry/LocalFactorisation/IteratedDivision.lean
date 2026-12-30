import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.LinearFactors
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section SdD
variable {B L : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] [Field L] [Algebra B L]
  {Ow : Submodule B L} {s : L → PowerSeries B} {t : L} {V : B → HPlace B L}

theorem exists_bounded_div_pow_succ (hH : IsLocalSeriesExpansion Ow s t V) {z0 : B} (hz0 : ‖z0‖ < 1) {P h : L} (hP : P ∈ Ow)
    (hvP : (V z0).1.valuation P = 1) (hh : h ∈ Ow) {k n : ℕ} (hnk : n < k)
    (hv : (V z0).1.valuation h ≤ (V z0).1.valuation (t - algebraMap B L z0) ^ k)
    {g : PowerSeries B} {C : ℝ} (hg : ∀ m, ‖PowerSeries.coeff m g‖ ≤ C)
    (he : s h = s P * (PowerSeries.X - algebraMap B (PowerSeries B) z0) ^ n * g) :
    ∃ g' : PowerSeries B, (∃ C' : ℝ, ∀ m, ‖PowerSeries.coeff m g'‖ ≤ C') ∧
      s h = s P * (PowerSeries.X - algebraMap B (PowerSeries B) z0) ^ (n + 1) * g' := by
  obtain ⟨q, c, ⟨Cq, hq⟩, hgq⟩ := exists_bounded_eq_X_sub_mul_add g hg hz0
  by_cases hc : c = 0
  · refine ⟨q, ⟨Cq, hq⟩, ?_⟩
    rw [he, hgq, hc, map_zero, add_zero]
    ring
  · exfalso
    have hpi := series_parameter_sub_const hH z0
    have hpn := series_pow₂ hH hpi.1 n
    obtain ⟨-, -, -, -, hmul, hsm, hbd, hun, hord⟩ := hH
    have hw := hmul _ hP _ hpn.1
    have hcw : (-c) • (P * (t - algebraMap B L z0) ^ n) ∈ Ow := Ow.smul_mem _ hw.1
    have hh1 := Ow.add_mem hh hcw
    have hmk : PowerSeries.mk (fun m => PowerSeries.coeff m (s P * q)) = s P * q :=
      PowerSeries.ext fun m => PowerSeries.coeff_mk _ _
    have hs1 : s (h + (-c) • (P * (t - algebraMap B L z0) ^ n)) =
        (PowerSeries.X - algebraMap B (PowerSeries B) z0) ^ (n + 1) * PowerSeries.mk (fun m => PowerSeries.coeff m (s P * q)) := by
      rw [(hmul _ hh _ hcw).2.1, hsm _ _ hw.1, hw.2.2, hpn.2, hpi.2, he, hgq, hmk, Algebra.smul_def, map_neg]
      ring
    obtain ⟨CP, hCP⟩ := hbd P hP
    have hv1 := hord _ hh1 z0 hz0 (n + 1) _ ⟨CP * Cq, norm_coeff_mul_le_mul₃ _ _ hCP hq⟩ hs1
    have hπ0 := valuation_ne_zero_of_isUnif₅ _ (hun z0 hz0)
    have hπ1 := (hun z0 hz0).1
    have hlt : (V z0).1.valuation (t - algebraMap B L z0) ^ (n + 1) < (V z0).1.valuation (t - algebraMap B L z0) ^ n :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hπ0) hπ1 (Nat.lt_succ_self n)
    have hcwv : (V z0).1.valuation (c • (P * (t - algebraMap B L z0) ^ n)) = (V z0).1.valuation (t - algebraMap B L z0) ^ n := by
      rw [Algebra.smul_def, map_mul, place_valuation_algebraMap_eq_one₂ _ hc, one_mul, map_mul, hvP, one_mul, map_pow]
    have hsum : h = (h + (-c) • (P * (t - algebraMap B L z0) ^ n)) + c • (P * (t - algebraMap B L z0) ^ n) := by
      rw [neg_smul]; abel
    have hlt2 : (V z0).1.valuation (h + (-c) • (P * (t - algebraMap B L z0) ^ n)) <
        (V z0).1.valuation (c • (P * (t - algebraMap B L z0) ^ n)) := by
      rw [hcwv]; exact lt_of_le_of_lt hv1 hlt
    have hvh : (V z0).1.valuation h = (V z0).1.valuation (t - algebraMap B L z0) ^ n := by
      rw [hsum, Valuation.map_add_eq_of_lt_right _ hlt2, hcwv]
    rw [hvh] at hv
    exact absurd hv (not_le.2 (lt_of_le_of_lt (pow_le_pow_right_of_le_one' hπ1.le hnk) hlt))

theorem exists_bounded_div_pow (hH : IsLocalSeriesExpansion Ow s t V) {z0 : B} (hz0 : ‖z0‖ < 1) {P h : L} (hP : P ∈ Ow)
    (hvP : (V z0).1.valuation P = 1) (hh : h ∈ Ow) {k : ℕ}
    (hv : (V z0).1.valuation h ≤ (V z0).1.valuation (t - algebraMap B L z0) ^ k)
    {g0 : PowerSeries B} {C0 : ℝ} (hg0 : ∀ m, ‖PowerSeries.coeff m g0‖ ≤ C0) (he0 : s h = s P * g0) :
    ∀ n ≤ k, ∃ g : PowerSeries B, (∃ C : ℝ, ∀ m, ‖PowerSeries.coeff m g‖ ≤ C) ∧
      s h = s P * (PowerSeries.X - algebraMap B (PowerSeries B) z0) ^ n * g := by
  intro n hn
  induction n with
  | zero => exact ⟨g0, ⟨C0, hg0⟩, by rw [pow_zero, mul_one, he0]⟩
  | succ n ih =>
    obtain ⟨g, ⟨C, hC⟩, he⟩ := ih (Nat.le_of_succ_le hn)
    exact exists_bounded_div_pow_succ hH hz0 hP hvP hh hn hv hC he

theorem exists_bounded_eq_prod_linear_mul (hH : IsLocalSeriesExpansion Ow s t V) {h : L} (hh : h ∈ Ow) (Z : Finset B) (kk : B → ℕ)
    (hZ : ∀ z ∈ Z, ‖z‖ < 1 ∧ (V z).1.valuation h ≤ (V z).1.valuation (t - algebraMap B L z) ^ kk z) :
    ∃ ψ : PowerSeries B, (∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n ψ‖ ≤ C) ∧
      s h = (∏ z ∈ Z, (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ kk z) * ψ := by
  induction Z using Finset.induction_on with
  | empty =>
    obtain ⟨C, hC⟩ := hH.2.2.2.2.2.2.1 h hh
    exact ⟨s h, ⟨C, hC⟩, by simp⟩
  | @insert z0 T hz0 ih =>
    obtain ⟨ψ, ⟨C, hC⟩, he⟩ := ih fun z hz => hZ z (Finset.mem_insert_of_mem hz)
    obtain ⟨hz0n, hv⟩ := hZ z0 (Finset.mem_insert_self _ _)
    have hP := series_prod_linear_pow hH T kk
    have hvP : (V z0).1.valuation (∏ z ∈ T, (t - algebraMap B L z) ^ kk z) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun z hz => ?_
      rw [map_pow, valuation_sub_eq_one_of_ne₃ _ (hH.2.2.2.2.2.2.2.1 z0 hz0n) (fun e => hz0 (e ▸ hz)), one_pow]
    obtain ⟨g, hg, he'⟩ := exists_bounded_div_pow hH hz0n hP.1 hvP hh hv hC (by rw [hP.2]; exact he) (kk z0) le_rfl
    refine ⟨g, hg, ?_⟩
    rw [he', hP.2, Finset.prod_insert hz0]
    ring
end SdD
end PadicSections.G.LocalCurveModels
