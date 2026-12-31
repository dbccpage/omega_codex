import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.FiniteDifferenceBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.TranslateDifference
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.RapidDecay
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex MeasureTheory
open scoped Nat
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J]

lemma iter_eq (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) (x w : J → ℂ) (h : ℝ) (N : ℕ) : ∀ (l : J → ℂ) (s : ℝ),
    (TranslateDifference (h • w))^[N] (fun l => ga d H r (x + l)) (l + s • w) = (dl (h : ℂ))^[N] (Phi d H r (x + l) w) s := by
  induction N with
  | zero => intro l s; simp only [Function.iterate_zero, id]; rw [Phi_real, add_assoc]
  | succ N ih =>
    intro l s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [TranslateDifference, dl]
    rw [ih l s, show l + s • w + h • w = l + (s + h) • w by rw [add_smul, add_assoc], ih l (s + h)]
    push_cast
    rfl

lemma iter_bound (d : J →₀ ℕ) (H : J → J → ℂ) (x w : J → ℂ) (h r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hh : |h| ≤ 1 / 2) (N T : ℕ) (K : ℝ)
    (hK : ∀ v : J → ℂ, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 * N → ‖Phi d H 1 v w ζ‖ * (1 + ‖v‖) ^ T ≤ K) (l : J → ℂ) :
    ‖(TranslateDifference (h • w))^[N] (fun l => ga d H r (x + l)) l‖ ≤
      (|h| * Real.sqrt r) ^ N * ((Real.sqrt r ^ (∑ j ∈ d.support, d j))⁻¹ *
        (K / (1 + ‖Real.sqrt r • (x + l)‖) ^ T)) := by
  have e := iter_eq d H r x w h N l 0
  simp only [zero_smul, add_zero, ofReal_zero] at e
  rw [e]
  set s := Real.sqrt r with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hr0
  have s1 : s ≤ 1 := Real.sqrt_le_one.2 hr1
  have := fd_bound (h : ℂ) (R := 1 / s) (by positivity) N (Phi d H r (x + l) w) (Phi_diff _ _ _ _ _)
    ((s ^ (∑ j ∈ d.support, d j))⁻¹ * (K / (1 + ‖s • (x + l)‖) ^ T)) ?_
  · have e2 : ‖(h : ℂ)‖ / (1 / s) = |h| * s := by
      rw [Complex.norm_real, Real.norm_eq_abs, one_div, div_inv_eq_mul]
    rwa [e2] at this
  intro z hz
  rw [Phi_scale d H r hr0, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz' : ‖(s : ℂ) * z‖ ≤ 2 * N := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s0]
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    have h1 : s * ‖z‖ ≤ s * (N * (|h| + 1 / s)) := mul_le_mul_of_nonneg_left hz s0.le
    have h2 : s * (N * (|h| + 1 / s)) = N * (s * |h| + 1) := by field_simp
    have h3 : s * |h| ≤ 1 := by nlinarith [abs_nonneg h]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hk := hK (s • (x + l)) ((s : ℂ) * z) hz'
  rw [le_div_iff₀ (by positivity)]
  exact hk

lemma int_major (x : J → ℂ) (s : ℝ) (hs : 0 < s) (T : ℕ) (hT : Module.finrank ℝ (J → ℂ) < T) :
    Integrable (fun l : J → ℂ => 1 / (1 + ‖s • (x + l)‖) ^ T) ∧
      ∫ l : J → ℂ, 1 / (1 + ‖s • (x + l)‖) ^ T =
        (s ^ Module.finrank ℝ (J → ℂ))⁻¹ * ∫ l : J → ℂ, 1 / (1 + ‖l‖) ^ T := by
  have hi : Integrable (fun l : J → ℂ => 1 / (1 + ‖l‖) ^ T) := by
    have := integrable_one_add_norm (E := J → ℂ) (μ := volume) (r := T) (by exact_mod_cast hT)
    refine this.congr (ae_of_all _ fun l => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  refine ⟨(hi.comp_smul hs.ne').comp_add_left x, ?_⟩
  rw [integral_add_left_eq_self (fun l : J → ℂ => 1 / (1 + ‖s • l‖) ^ T) x,
    Measure.integral_comp_smul volume (fun l : J → ℂ => 1 / (1 + ‖l‖) ^ T) s, smul_eq_mul, abs_of_pos (by positivity)]

lemma prod_sum (ι : Type) [Fintype ι] [DecidableEq ι] : Summable fun k : ι → ℤ => ∏ j, 1 / (1 + |(k j : ℝ)|) ^ 2 := by
  have s0 : Summable fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun n => ?_
    push_cast; ring
  have s1 : Summable fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2 :=
    .of_nat_of_neg (by simpa using s0) (by simpa using s0)
  refine summable_of_sum_le (c := ∏ _t : ι, ∑' n : ℤ, 1 / (1 + |(n : ℝ)|) ^ 2) (fun k => by positivity) fun s => ?_
  calc _ ≤ ∑ k ∈ Fintype.piFinset fun t => s.image (fun k : ι → ℤ => k t), ∏ t, 1 / (1 + |((k t : ℤ) : ℝ)|) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Fintype.mem_piFinset.2 fun t => Finset.mem_image_of_mem _ hk)
          fun _ _ _ => by positivity
    _ = ∏ t, ∑ n ∈ s.image (fun k : ι → ℤ => k t), 1 / (1 + |((n : ℤ) : ℝ)|) ^ 2 :=
        (Finset.prod_univ_sum _ fun _ (n : ℤ) => 1 / (1 + |(n : ℝ)|) ^ 2).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t _ => s1.sum_le_tsum _ fun _ _ => by positivity

lemma max_coord {ι : Type} [Fintype ι] (k : ι → ℤ) (hk : k ≠ 0) (N : ℕ) (hN : 2 * Fintype.card ι ≤ N) :
    ∃ i, k i ≠ 0 ∧ (1 / (2 * |(k i : ℝ)|)) ^ N ≤ 4 ^ Fintype.card ι * ∏ j, 1 / (1 + |(k j : ℝ)|) ^ 2 := by
  have : Nonempty ι := by
    by_contra h
    exact hk (funext fun j => (h ⟨j⟩).elim)
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => |(k j : ℝ)|
  have ki : k i ≠ 0 := by
    intro h0
    apply hk
    funext j
    have := hi j
    rw [h0] at this
    simp only [Int.cast_zero, abs_zero] at this
    exact_mod_cast abs_nonpos_iff.1 this
  refine ⟨i, ki, ?_⟩
  set a := |(k i : ℝ)|
  have a1 : 1 ≤ a := by
    simp only [a]
    have : (1 : ℝ) ≤ |(k i : ℤ)| := by exact_mod_cast Int.one_le_abs ki
    simpa using this
  have hP : ∏ j, (1 + |(k j : ℝ)|) ^ 2 ≤ 4 ^ Fintype.card ι * a ^ (2 * Fintype.card ι) := by
    calc ∏ j, (1 + |(k j : ℝ)|) ^ 2 ≤ ∏ _j : ι, (2 * a) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
            pow_le_pow_left₀ (by positivity) (by linarith [hi j]) 2
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_pow, pow_mul]; norm_num
  have hP0 : 0 < ∏ j, (1 + |(k j : ℝ)|) ^ 2 := Finset.prod_pos fun _ _ => by positivity
  rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div, le_div_iff₀ hP0]
  calc (1 / (2 * a)) ^ N * ∏ j, (1 + |(k j : ℝ)|) ^ 2 ≤ (1 / a) ^ (2 * Fintype.card ι) * (4 ^ Fintype.card ι * a ^ (2 * Fintype.card ι)) := by
        refine mul_le_mul ?_ hP hP0.le (by positivity)
        calc (1 / (2 * a)) ^ N ≤ (1 / a) ^ N := pow_le_pow_left₀ (by positivity)
              (one_div_le_one_div_of_le (by positivity) (by linarith)) N
          _ ≤ (1 / a) ^ (2 * Fintype.card ι) :=
              pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ a1 (by positivity)) hN
    _ = 4 ^ Fintype.card ι := by
        rw [one_div, inv_pow]; field_simp

end ArtinGaloisProofs.ThetaPoissonAsymptotics
