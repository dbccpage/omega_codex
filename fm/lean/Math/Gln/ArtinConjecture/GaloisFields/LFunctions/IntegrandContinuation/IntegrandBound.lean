import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.OpenStrip
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PsiContinuation
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

lemma norm_prod_prod_le_pow {m m' : ℕ} (g : Fin m → Fin m' → ℂ) (c : ℝ) (h : ∀ a b, ‖g a b‖ ≤ c) :
    ‖∏ a, ∏ b, g a b‖ ≤ c ^ (m * m') := by
  have hc : ∀ a b, 0 ≤ ‖g a b‖ := fun _ _ => norm_nonneg _
  rw [Complex.norm_prod]
  calc ∏ a, ‖∏ b, g a b‖ ≤ ∏ _a : Fin m, c ^ m' := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro a _
        rw [Complex.norm_prod]
        calc ∏ b, ‖g a b‖ ≤ ∏ _b : Fin m', c := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => h a b)
          _ = c ^ m' := by simp
    _ = c ^ (m * m') := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

lemma mul_le_mul_seven {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ a3)
    (p4 : 0 ≤ a4) (p5 : 0 ≤ a5) (p6 : 0 ≤ a6) (p7 : 0 ≤ a7) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤ b1 * b2 * b3 * b4 * b5 * b6 * b7 := by
  have q1 := p1.trans h1; have q2 := p2.trans h2; have q3 := p3.trans h3; have q4 := p4.trans h4
  have q5 := p5.trans h5; have q6 := p6.trans h6
  refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 p2 q1) h3 p3 (by positivity))
    h4 p4 (by positivity)) h5 p5 (by positivity)) h6 p6 (by positivity)) h7 p7 (by positivity)

lemma rpow_pow' (P e : ℝ) (hP : 0 ≤ P) (N : ℕ) : (P ^ e) ^ N = P ^ (e * (N : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hP]

theorem norm_continuedIntegrand_le (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (π' : Fin m' → Form k)
    (s : Fin m' → ℂ) (u : Fin m → ℂ) (κ₀ : ℝ) (hκ0 : 0 ≤ κ₀) (hκ₀ : ∀ a, |(u a).re| ≤ κ₀)
    (KA : Fin m → ℝ) (hKA : ∀ a, 0 ≤ KA a)
    (hA : ∀ a, ‖AsC (W0 T Tw n gc) 1 (π a) (u a)‖ ≤ KA a * Real.exp (‖u a‖ ^ (3 / 2 : ℝ)))
    (K3 cc e3 : ℝ) (hK3 : 0 ≤ K3) (hcc : 1 ≤ cc) (he3 : 0 ≤ e3)
    (h3 : ∀ a b, a < b → ‖DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) (u a + u b)‖ ≤ K3 * (cc * (2 + ‖u a + u b‖)) ^ e3)
    (KE : Fin m → ℝ) (hKE : ∀ a, 0 ≤ KE a) (Xv : ℝ) (hX : 0 < Xv)
    (h5 : ∀ a, ‖(eps Tw i (π a) (u a))⁻¹‖ ≤ KE a * Xv ^ (((base T).rank (π a) : ℝ) * (u a).re))
    (K6 KP cc6 e6 : ℝ) (hK6 : 0 ≤ K6) (hKP : 0 ≤ KP) (hcc6 : 1 ≤ cc6) (he6 : 0 ≤ e6)
    (hc' : ∀ b, 1 ≤ (base T).cond (π' b))
    (h6 : ∀ a b, ‖DEz (W0 T Tw n gc) (π a) (π' b) (u a - s b)‖ ≤
      K6 * (cc6 * (base T).cond (π' b) * (2 + ‖u a - s b‖)) ^ e6)
    (h6' : ∀ a b, ‖exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + s b)) ((W0 T Tw n gc).dat (π' b)))‖ ≤
      KP * (base T).cond (π' b))
    (Mb : ℕ) (hm' : m' ≤ Mb) (Ew : ℝ) (hEw : (e6 + 1) * m ≤ Ew)
    (KM : ℝ) (h7 : ‖ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) π) (s, Fin.append (-s) u)‖ ≤ KM)
    (KG : ℝ) (hG : ∀ S : ℝ, 0 ≤ S → Real.exp (-(1 / ((m : ℝ) + 1) * S ^ 2) + (∑ a, ‖x a‖) * S +
        (m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ)) *
      (2 + κ₀ + S) ^ ((1 + e3) * ((m * m : ℕ) : ℝ) + ((m * m : ℕ) : ℝ) + e6 * ((m * Mb : ℕ) : ℝ)) *
        (1 + S) ^ (2 * (m : ℝ)) ≤ KG) :
    ‖PsiE T Tw n gc R i π x π' s u‖ ≤
      (KG * Real.exp ((m : ℝ) * κ₀ ^ 2 + (∑ a, ‖x a‖) * κ₀) * (∏ a, 2 * KA a) *
        (1 + 2 * K3 * (2 * cc) ^ e3) ^ (m * m) * 2 ^ (m * m) * (1 + K6 * KP * cc6 ^ e6) ^ (m * Mb) *
        (∏ a, KE a) * KM) *
      (∏ b, (base T).cond (π' b) * (1 + ‖s b‖)) ^ Ew *
      Xv ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
  set S : ℝ := ∑ a, |(u a).im| with hSdef
  set Xs : ℝ := ∑ a, ‖x a‖ with hXs
  set P : ℝ := 2 + κ₀ + S with hPdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hXs0 : 0 ≤ Xs := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hP1 : 1 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have him : ∀ a, |(u a).im| ≤ S := fun a =>
    Finset.single_le_sum (f := fun a => |(u a).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hu : ∀ a, ‖u a‖ ≤ κ₀ + S := fun a =>
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hκ₀ a) (him a))
  have hn1 : ‖exp (∑ a, (u a ^ 2 + x a * u a))‖ ≤
      Real.exp ((m : ℝ) * κ₀ ^ 2 + Xs * κ₀) * Real.exp (Xs * S - 1 / ((m : ℝ) + 1) * S ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add, Complex.re_sum]
    apply Real.exp_le_exp.2
    have hre : ∀ a, (u a ^ 2 + x a * u a).re ≤ κ₀ ^ 2 - (u a).im ^ 2 + ‖x a‖ * (κ₀ + S) := by
      intro a
      have e1 : (u a ^ 2).re = (u a).re ^ 2 - (u a).im ^ 2 := by rw [sq, Complex.mul_re]; ring
      have e2 : (u a).re ^ 2 ≤ κ₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hκ₀ a) 2
      have e3 : (x a * u a).re ≤ ‖x a‖ * (κ₀ + S) :=
        (Complex.re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hu a) (norm_nonneg _))
      rw [add_re, e1]; linarith
    have hQ : S ^ 2 ≤ (m : ℝ) * ∑ a, (u a).im ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun a => |(u a).im|)
      simpa [sq_abs] using this
    have hQ0 : 0 ≤ ∑ a, (u a).im ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hQ' : 1 / ((m : ℝ) + 1) * S ^ 2 ≤ ∑ a, (u a).im ^ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ a, (u a ^ 2 + x a * u a).re ≤ ∑ a, (κ₀ ^ 2 - (u a).im ^ 2 + ‖x a‖ * (κ₀ + S)) :=
          Finset.sum_le_sum fun a _ => hre a
      _ = (m : ℝ) * κ₀ ^ 2 - ∑ a, (u a).im ^ 2 + Xs * (κ₀ + S) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]; simp [hXs]
      _ ≤ _ := by nlinarith
  have hn2 : ‖∏ a, 2 * AsC (W0 T Tw n gc) 1 (π a) (u a)‖ ≤
      (∏ a, 2 * KA a) * Real.exp ((m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ)) := by
    rw [Complex.norm_prod, Real.exp_nat_mul]
    calc ∏ a, ‖2 * AsC (W0 T Tw n gc) 1 (π a) (u a)‖ ≤ ∏ a, (2 * KA a * Real.exp ((κ₀ + S) ^ (3 / 2 : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => ?_)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [norm_mul, Complex.norm_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hA a).trans (mul_le_mul_of_nonneg_left ?_ (hKA a))) (by norm_num)
    exact Real.exp_le_exp.2 (Real.rpow_le_rpow (norm_nonneg _) (hu a) (by norm_num))
  have hn3 : ‖∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else u a + u b) *
        DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) (u a + u b) else 1‖ ≤
      (1 + 2 * K3 * (2 * cc) ^ e3) ^ (m * m) * P ^ ((1 + e3) * ((m * m : ℕ) : ℝ)) := by
    have hA3 : 0 ≤ 2 * K3 * (2 * cc) ^ e3 := by
      have : 0 ≤ (2 * cc) ^ e3 := Real.rpow_nonneg (by linarith) _
      positivity
    have hPe : 1 ≤ P ^ (1 + e3) := Real.one_le_rpow hP1 (by linarith)
    have key : ∀ a b, ‖if a < b then (if π a = conjugateDualForm (π b) then 1 else u a + u b) *
        DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) (u a + u b) else 1‖ ≤ (1 + 2 * K3 * (2 * cc) ^ e3) * P ^ (1 + e3) := by
      intro a b
      by_cases hab : a < b
      · rw [if_pos hab, norm_mul]
        have t1 : ‖(if π a = conjugateDualForm (π b) then (1 : ℂ) else u a + u b)‖ ≤ 2 * P := by
          split_ifs
          · rw [norm_one]; linarith
          · exact (norm_add_le _ _).trans (by linarith [hu a, hu b])
        have t2 : ‖DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) (u a + u b)‖ ≤ K3 * (cc * (2 * P)) ^ e3 := by
          refine (h3 a b hab).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ he3) hK3)
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          linarith [norm_add_le (u a) (u b), hu a, hu b]
        have t3 : K3 * (cc * (2 * P)) ^ e3 = K3 * (2 * cc) ^ e3 * P ^ e3 := by
          rw [show cc * (2 * P) = (2 * cc) * P by ring, Real.mul_rpow (by linarith) hPpos.le]; ring
        have t4 : P ^ (1 + e3) = P * P ^ e3 := by rw [Real.rpow_add hPpos, Real.rpow_one]
        calc _ ≤ (2 * P) * (K3 * (cc * (2 * P)) ^ e3) :=
              mul_le_mul t1 t2 (norm_nonneg _) (by linarith)
          _ = 2 * K3 * (2 * cc) ^ e3 * P ^ (1 + e3) := by rw [t3, t4]; ring
          _ ≤ _ := by nlinarith
      · rw [if_neg hab, norm_one]
        nlinarith
    refine (norm_prod_prod_le_pow _ _ key).trans (le_of_eq ?_)
    rw [mul_pow, rpow_pow' P _ hPpos.le]
  have hn4 : ‖∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else 1‖ ≤
      2 ^ (m * m) * P ^ (((m * m : ℕ) : ℝ)) := by
    have key : ∀ a b, ‖(if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ ≤ 2 * P := by
      intro a b
      split_ifs
      · exact (norm_sub_le _ _).trans (by linarith [hu a, hu b])
      · rw [norm_one]; linarith
    refine (norm_prod_prod_le_pow _ _ key).trans (le_of_eq ?_)
    rw [mul_pow, Real.rpow_natCast]
  have hn5 : ‖(∏ a, eps Tw i (π a) (u a))⁻¹‖ ≤
      (∏ a, KE a) * Xv ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) := by
    rw [← Finset.prod_inv_distrib, Complex.norm_prod, Real.rpow_sum_of_pos hX, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => h5 a)
  have hn6 : ‖∏ a, ∏ b, DEz (W0 T Tw n gc) (π a) (π' b) (u a - s b) *
        exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + s b)) ((W0 T Tw n gc).dat (π' b)))‖ ≤
      (1 + K6 * KP * cc6 ^ e6) ^ (m * Mb) * P ^ (e6 * ((m * Mb : ℕ) : ℝ)) *
        (∏ b, (base T).cond (π' b) * (1 + ‖s b‖)) ^ Ew := by
    set A6 : ℝ := 1 + K6 * KP * cc6 ^ e6 with hA6
    have hc6e : 0 ≤ cc6 ^ e6 := Real.rpow_nonneg (by linarith) _
    have hA6' : 1 ≤ A6 := by have : 0 ≤ K6 * KP * cc6 ^ e6 := by positivity
                             linarith
    have hw1 : ∀ b, 1 ≤ (base T).cond (π' b) * (1 + ‖s b‖) := fun b =>
      one_le_mul_of_one_le_of_one_le (hc' b) (by linarith [norm_nonneg (s b)])
    have hPe6 : 1 ≤ P ^ e6 := Real.one_le_rpow hP1 he6
    have key : ∀ a b, ‖DEz (W0 T Tw n gc) (π a) (π' b) (u a - s b) *
        exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + s b)) ((W0 T Tw n gc).dat (π' b)))‖ ≤
        A6 * P ^ e6 * ((base T).cond (π' b) * (1 + ‖s b‖)) ^ (e6 + 1) := by
      intro a b
      set w := (base T).cond (π' b) * (1 + ‖s b‖) with hw
      have hc0 : 0 ≤ (base T).cond (π' b) := by linarith [hc' b]
      have hw0 : 0 < w := by linarith [hw1 b]
      rw [norm_mul]
      have t1 : ‖DEz (W0 T Tw n gc) (π a) (π' b) (u a - s b)‖ ≤ K6 * (cc6 ^ e6 * P ^ e6 * w ^ e6) := by
        refine (h6 a b).trans (mul_le_mul_of_nonneg_left ?_ hK6)
        rw [← Real.mul_rpow (by linarith) hPpos.le, ← Real.mul_rpow (by positivity) hw0.le]
        refine Real.rpow_le_rpow (by positivity) ?_ he6
        have : 2 + ‖u a - s b‖ ≤ P * (1 + ‖s b‖) := by
          have := norm_sub_le (u a) (s b)
          nlinarith [hu a, norm_nonneg (s b)]
        calc cc6 * (base T).cond (π' b) * (2 + ‖u a - s b‖) ≤ cc6 * (base T).cond (π' b) * (P * (1 + ‖s b‖)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = cc6 * P * w := by rw [hw]; ring
      have t2 : ‖exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + s b)) ((W0 T Tw n gc).dat (π' b)))‖ ≤ KP * w := by
        refine (h6' a b).trans (mul_le_mul_of_nonneg_left ?_ hKP)
        rw [hw]; nlinarith [norm_nonneg (s b)]
      have t3 : w ^ (e6 + 1) = w ^ e6 * w := by rw [Real.rpow_add hw0, Real.rpow_one]
      calc _ ≤ K6 * (cc6 ^ e6 * P ^ e6 * w ^ e6) * (KP * w) :=
            mul_le_mul t1 t2 (norm_nonneg _) (by positivity)
        _ = (K6 * KP * cc6 ^ e6) * P ^ e6 * w ^ (e6 + 1) := by rw [t3]; ring
        _ ≤ A6 * P ^ e6 * w ^ (e6 + 1) := by
            have : 0 ≤ P ^ e6 * w ^ (e6 + 1) := by positivity
            nlinarith
    rw [Complex.norm_prod]
    calc ∏ a, ‖∏ b, DEz (W0 T Tw n gc) (π a) (π' b) (u a - s b) *
          exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + s b)) ((W0 T Tw n gc).dat (π' b)))‖
        ≤ ∏ _a : Fin m, ((A6 * P ^ e6) ^ m' * ∏ b, ((base T).cond (π' b) * (1 + ‖s b‖)) ^ (e6 + 1)) := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro a _
          rw [Complex.norm_prod]
          calc _ ≤ ∏ b, (A6 * P ^ e6 * ((base T).cond (π' b) * (1 + ‖s b‖)) ^ (e6 + 1)) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => key a b)
            _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (A6 * P ^ e6) ^ (m' * m) * ∏ b, ((base T).cond (π' b) * (1 + ‖s b‖)) ^ ((e6 + 1) * (m : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← Finset.prod_pow]
          congr 1
          refine Finset.prod_congr rfl fun b _ => ?_
          exact rpow_pow' _ _ (by linarith [hw1 b]) m
      _ ≤ (A6 * P ^ e6) ^ (m * Mb) * ∏ b, ((base T).cond (π' b) * (1 + ‖s b‖)) ^ Ew := by
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun b _ => by linarith [Real.one_le_rpow (hw1 b) (show 0 ≤ (e6 + 1) * (m : ℝ) by positivity)]) (by positivity)
          · refine pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA6' hPe6) ?_
            rw [mul_comm m' m]; exact Nat.mul_le_mul_left m hm'
          · exact Finset.prod_le_prod₀ (fun b _ => by linarith [Real.one_le_rpow (hw1 b) (show 0 ≤ (e6 + 1) * (m : ℝ) by positivity)])
              (fun b _ => Real.rpow_le_rpow_of_exponent_le (hw1 b) hEw)
      _ = _ := by
          rw [mul_pow, rpow_pow' P _ hPpos.le, Real.finsetProd_rpow _ _ (fun b _ => by linarith [hw1 b])]
  have hKM : 0 ≤ KM := (norm_nonneg _).trans h7
  have hW0 : 0 ≤ ∏ b, (base T).cond (π' b) * (1 + ‖s b‖) :=
    Finset.prod_nonneg fun b _ => mul_nonneg (by linarith [hc' b]) (by positivity)
  have h1S : 0 < 1 + S := by linarith
  have hGeq : Real.exp (Xs * S - 1 / ((m : ℝ) + 1) * S ^ 2) * Real.exp ((m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ)) *
      P ^ ((1 + e3) * ((m * m : ℕ) : ℝ)) * P ^ (((m * m : ℕ) : ℝ)) * P ^ (e6 * ((m * Mb : ℕ) : ℝ)) =
      Real.exp (-(1 / ((m : ℝ) + 1) * S ^ 2) + Xs * S + (m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ)) *
        P ^ ((1 + e3) * ((m * m : ℕ) : ℝ) + ((m * m : ℕ) : ℝ) + e6 * ((m * Mb : ℕ) : ℝ)) := by
    rw [Real.rpow_add hPpos, Real.rpow_add hPpos, ← Real.exp_add,
      show Xs * S - 1 / ((m : ℝ) + 1) * S ^ 2 + (m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ) =
        -(1 / ((m : ℝ) + 1) * S ^ 2) + Xs * S + (m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ) by ring]
    ring
  have hprod : (1 + S) ^ (-2 * (m : ℝ)) ≤ ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
    calc (1 + S) ^ (-2 * (m : ℝ)) = ∏ _a : Fin m, (1 + S) ^ (-2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, rpow_pow' _ _ h1S.le]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg h1S.le _)
          (fun a _ => Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [him a]) (by norm_num))
  have hGle : Real.exp (-(1 / ((m : ℝ) + 1) * S ^ 2) + Xs * S + (m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ)) *
        P ^ ((1 + e3) * ((m * m : ℕ) : ℝ) + ((m * m : ℕ) : ℝ) + e6 * ((m * Mb : ℕ) : ℝ)) ≤
      KG * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
    have h := hG S hS0
    set G := Real.exp (-(1 / ((m : ℝ) + 1) * S ^ 2) + Xs * S + (m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ)) *
        P ^ ((1 + e3) * ((m * m : ℕ) : ℝ) + ((m * m : ℕ) : ℝ) + e6 * ((m * Mb : ℕ) : ℝ)) with hGd
    have hG0 : 0 ≤ G := by positivity
    have hp : 0 < (1 + S) ^ (2 * (m : ℝ)) := Real.rpow_pos_of_pos h1S _
    have hKG : 0 ≤ KG := le_trans (by positivity) h
    have e1 : (1 + S) ^ (-2 * (m : ℝ)) = ((1 + S) ^ (2 * (m : ℝ)))⁻¹ := by
      rw [show (-2 * (m : ℝ)) = -(2 * (m : ℝ)) by ring, Real.rpow_neg h1S.le]
    calc G = G * (1 + S) ^ (2 * (m : ℝ)) * (1 + S) ^ (-2 * (m : ℝ)) := by
          rw [e1, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
      _ ≤ KG * (1 + S) ^ (-2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg h1S.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hKG
  have hc0 : 0 ≤ Real.exp ((m : ℝ) * κ₀ ^ 2 + Xs * κ₀) * (∏ a, 2 * KA a) *
        (1 + 2 * K3 * (2 * cc) ^ e3) ^ (m * m) * 2 ^ (m * m) * (1 + K6 * KP * cc6 ^ e6) ^ (m * Mb) *
        (∏ a, KE a) * KM := by
    have : 0 ≤ ∏ a, 2 * KA a := Finset.prod_nonneg fun a _ => by linarith [hKA a]
    have : 0 ≤ ∏ a, KE a := Finset.prod_nonneg fun a _ => hKE a
    have : 0 ≤ (2 * cc) ^ e3 := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ cc6 ^ e6 := Real.rpow_nonneg (by linarith) _
    positivity
  have hXp : 0 ≤ Xv ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) := Real.rpow_nonneg hX.le _
  have hWp : 0 ≤ (∏ b, (base T).cond (π' b) * (1 + ‖s b‖)) ^ Ew := Real.rpow_nonneg hW0 _
  calc ‖PsiE T Tw n gc R i π x π' s u‖ ≤ _ := by
        simp only [PsiE, norm_mul]
        refine mul_le_mul_seven hn1 hn2 hn3 hn4 hn5 hn6 h7 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    _ = (Real.exp ((m : ℝ) * κ₀ ^ 2 + Xs * κ₀) * (∏ a, 2 * KA a) *
        (1 + 2 * K3 * (2 * cc) ^ e3) ^ (m * m) * 2 ^ (m * m) * (1 + K6 * KP * cc6 ^ e6) ^ (m * Mb) *
        (∏ a, KE a) * KM) * (∏ b, (base T).cond (π' b) * (1 + ‖s b‖)) ^ Ew *
          Xv ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) *
        (Real.exp (Xs * S - 1 / ((m : ℝ) + 1) * S ^ 2) * Real.exp ((m : ℝ) * (κ₀ + S) ^ (3 / 2 : ℝ)) *
          P ^ ((1 + e3) * ((m * m : ℕ) : ℝ)) * P ^ (((m * m : ℕ) : ℝ)) * P ^ (e6 * ((m * Mb : ℕ) : ℝ))) := by ring
    _ ≤ _ := by
        rw [hGeq]
        calc _ ≤ (Real.exp ((m : ℝ) * κ₀ ^ 2 + Xs * κ₀) * (∏ a, 2 * KA a) *
            (1 + 2 * K3 * (2 * cc) ^ e3) ^ (m * m) * 2 ^ (m * m) * (1 + K6 * KP * cc6 ^ e6) ^ (m * Mb) *
            (∏ a, KE a) * KM) * (∏ b, (base T).cond (π' b) * (1 + ‖s b‖)) ^ Ew *
              Xv ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) * (KG * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hGle (by positivity)
          _ = _ := by ring

end ArtinGaloisProofs.PsiContinuation
