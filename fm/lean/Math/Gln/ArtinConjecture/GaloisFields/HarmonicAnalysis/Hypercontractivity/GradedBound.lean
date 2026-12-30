import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.TensorisationFintype
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.GradedOrthonormalBasis
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.GradedBoundReduction
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory ComplexConjugate ArtinGalois.BalanceStatements
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma sqrt_nat_le (n : ℕ) : Real.sqrt (n : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = n := Real.sqrt_sq (by positivity)

theorem core_holds : GradedL2L4Bound := by
  intro M nq ε hε
  set ε' := ε / 4 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨S, hS0, hS⟩ := unif M ε' hε'0
  set ρ := (2 : ℝ) ^ (-ε') with hρ
  set N0 : ℕ := ⌈(2 * S) ^ (1 / ε')⌉₊
  set Abad := (1 + 4 * (ρ * S) ^ 2) ^ 2
  have hAbad : 1 ≤ Abad := by
    have : 1 ≤ 1 + 4 * (ρ * S) ^ 2 := by nlinarith [sq_nonneg (ρ * S)]
    nlinarith
  refine ⟨Abad ^ nq N0, ?_⟩
  intro V _ G _ _ _ _ _ _ _ _ μ _ _ q E hG l hl F hF
  classical
  obtain ⟨K0, hKl⟩ := ArtinGalois.MeanValueTheory.kernLoc_holds M 1 one_pos
  have hGv : ∀ v, Graded (V := Unit) (G := fun _ => G v) (fun _ => q v) (fun _ => E v) M (fun _ => 1) := fun v =>
    { two := fun _ => hG.two v
      cardFilterLe := fun x => (Finset.card_le_univ _).trans (by simp)
      cont := fun _ => hG.cont v
      zero := fun _ => hG.zero v
      mono := fun _ => hG.mono v
      mul := fun _ => hG.mul v
      cj := fun _ => hG.cj v
      inv := fun _ => hG.inv v
      dim := fun _ => hG.dim v }
  set L : ℕ := ⌈l⌉₊
  choose d e j hmem hon hspan hsum hrest using fun v => hKl (G v) (μ v) (q v) (E v) (fun _ => 1) (hGv v) L
  have hem : ∀ v a, Measurable (e v a) := fun v a => (hG.cont v _ _ (hmem v a).2).measurable
  have hfacts := fun v => loc_facts (μ v) (E v) (hG.zero v) (d v) (e v) (j v) L (hmem v) (hon v) (hspan v)
    (hsum v) (hem v)
  set Mb : ℝ := ∑ v, (d v : ℝ)
  have hMb0 : 0 ≤ Mb := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hMb : ∀ v a x, ‖e v a x‖ ≤ Mb := fun v a x =>
    ((hfacts v).1 a x).trans (Finset.single_le_sum (f := fun v => (d v : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ v))
  set r : V → ℝ := fun v => (q v : ℝ) ^ (-ε')
  have hq2 : ∀ v, (2 : ℝ) ≤ q v := fun v => by exact_mod_cast hG.two v
  have hr0 : ∀ v, 0 ≤ r v := fun v => Real.rpow_nonneg (by linarith [hq2 v]) _
  have hrρ : ∀ v, r v ≤ ρ := fun v =>
    Real.rpow_le_rpow_of_nonpos (by norm_num) (hq2 v) (by linarith)
  set w : ∀ v, Fin (d v) → ℂ := fun v a => ((r v ^ j v a : ℝ) : ℂ)
  set A : V → ℝ := fun v => if r v * S ≤ 1 / 2 then 1 else (1 + 4 * (r v * S) ^ 2) ^ 2
  have hA0 : ∀ v, 0 ≤ A v := fun v => by simp only [A]; split_ifs <;> positivity
  have hLv : ∀ v (β : Fin (d v) → ℂ), ∫ x, ‖∑ a, w v a * β a * e v a x‖ ^ 4 ∂μ v ≤ A v * (∑ a, ‖β a‖ ^ 2) ^ 2 := by
    intro v β
    refine local_coef (μ v) (d v) (e v) (j v) (hem v) Mb (hMb v) (hon v) (hsum v) (hfacts v).2.1 (hfacts v).2.2.1
      (r v) (hr0 v) L (fun a => (hmem v a).1) (r v * S) ?_ β
    refine le_trans ?_ (hS (r v) (hr0 v) (hrρ v) L)
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hr0 v) _)
    haveI := (hG.dim v k).1
    have h1 := (hfacts v).2.2.2 k (hG.dim v k).1
    have h2 := (hG.dim v k).2
    calc Real.sqrt ((Finset.univ.filter (j v · = k)).card) ≤ ((Finset.univ.filter (j v · = k)).card : ℝ) :=
          sqrt_nat_le _
      _ ≤ (M * (1 + k) ^ M : ℕ) := by exact_mod_cast h1.trans h2
      _ = (M : ℝ) * (1 + k) ^ M := by push_cast; ring
  obtain ⟨c, hc, hFc⟩ := rep q hG.two E d e j L (hspan) l (Nat.le_ceil l) hF
  set W : (∀ v, Fin (d v)) → ℝ := fun a => ∏ v, r v ^ j v (a v)
  have hW : ∀ a, W a = ((∏ v, q v ^ j v (a v) : ℕ) : ℝ) ^ (-ε') := fun a => by
    simp only [W, r]
    push_cast
    rw [← Real.finset_prod_rpow _ _ (fun v _ => by positivity)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm]
  have hWpos : ∀ a, 0 < W a := fun a => by
    rw [hW]; exact Real.rpow_pos_of_pos (by exact_mod_cast Finset.prod_pos fun v _ => pow_pos (by linarith [hG.two v]) _) _
  set c' : (∀ v, Fin (d v)) → ℂ := fun a => c a / (W a : ℂ)
  have hFc' : ∀ x, F x = ∑ a, c' a * ∏ v, (w v (a v) * e v (a v) (x v)) := fun x => by
    rw [hFc x]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib]
    have : ∏ v, w v (a v) = (W a : ℂ) := by simp only [w, W]; push_cast; rfl
    rw [this]
    have hW0 : (W a : ℂ) ≠ 0 := by exact_mod_cast (hWpos a).ne'
    simp only [c']
    field_simp
  have htens := tens_fintype V G μ d e w A Mb hMb0 hem hMb hA0 hLv c'
  have hpar := parseval_pi μ d e hem Mb hMb0 hMb hon c
  have hF2 : ∫ x, ‖F x‖ ^ 2 ∂Measure.pi μ = ∑ a, ‖c a‖ ^ 2 := by
    rw [← hpar]; congr 1; funext x; rw [hFc x]
  have hF4 : ∫ x, ‖F x‖ ^ 4 ∂Measure.pi μ = ∫ x, ‖∑ a, c' a * ∏ v, (w v (a v) * e v (a v) (x v))‖ ^ 4 ∂Measure.pi μ := by
    congr 1; funext x; rw [hFc' x]
  have hl0 : 0 < l := by linarith
  have hc' : ∑ a, ‖c' a‖ ^ 2 ≤ l ^ (2 * ε') * ∑ a, ‖c a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h0 : c a = 0
    · simp [c', h0]
    · have hla := hc a h0
      have hWl : l ^ (-ε') ≤ W a := by
        rw [hW]
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Finset.prod_pos fun v _ => pow_pos (by linarith [hG.two v]) _) hla (by linarith)
      have hnorm : ‖c' a‖ = ‖c a‖ / W a := by
        simp only [c', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hWpos a)]
      rw [hnorm, div_pow]
      have hlp : 0 < l ^ (-ε') := Real.rpow_pos_of_pos hl0 _
      have h2 : (W a) ^ 2 ≥ (l ^ (-ε')) ^ 2 := pow_le_pow_left₀ hlp.le hWl 2
      have e3 : l ^ (2 * ε') = ((l ^ (-ε')) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_neg hl0.le]; congr 1; push_cast; ring
      rw [e3, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h2) (sq_nonneg _)
  have hAprod : ∏ v, A v ≤ Abad ^ nq N0 := by
    have hbad : ∀ v, ¬ (r v * S ≤ 1 / 2) → q v ≤ N0 := fun v hv => by
      push_neg at hv
      have hSpos : 0 < S := by
        by_contra hS'; push_neg at hS'
        have : r v * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hr0 v) hS'
        linarith
      have hqpos : (0 : ℝ) < q v := by linarith [hq2 v]
      have h1 : (q v : ℝ) ^ ε' < 2 * S := by
        have : (q v : ℝ) ^ ε' * r v = 1 := by
          simp only [r]; rw [← Real.rpow_add hqpos]; simp
        nlinarith [Real.rpow_pos_of_pos hqpos ε']
      have h2 : (q v : ℝ) < (2 * S) ^ (1 / ε') := by
        have := Real.rpow_lt_rpow (Real.rpow_nonneg hqpos.le _) h1 (by positivity : 0 < 1 / ε')
        rwa [← Real.rpow_mul hqpos.le, mul_one_div_cancel hε'0.ne', Real.rpow_one] at this
      have h3 := h2.le.trans (Nat.le_ceil _)
      exact_mod_cast h3
    have hAv : ∀ v, A v ≤ if q v ≤ N0 then Abad else 1 := fun v => by
      simp only [A]
      split_ifs with h1 h2 h2
      · exact hAbad
      · exact le_rfl
      · have hδ : r v * S ≤ ρ * S := mul_le_mul_of_nonneg_right (hrρ v) hS0
        have : (r v * S) ^ 2 ≤ (ρ * S) ^ 2 := pow_le_pow_left₀ (mul_nonneg (hr0 v) hS0) hδ 2
        have h4 : 1 + 4 * (r v * S) ^ 2 ≤ 1 + 4 * (ρ * S) ^ 2 := by linarith
        exact pow_le_pow_left₀ (by positivity) h4 2
      · exact absurd (hbad v h1) h2
    calc ∏ v, A v ≤ ∏ v, (if q v ≤ N0 then Abad else 1) :=
          Finset.prod_le_prod₀ (fun v _ => hA0 v) fun v _ => hAv v
      _ = Abad ^ (Finset.univ.filter fun v => q v ≤ N0).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      _ ≤ Abad ^ nq N0 := pow_le_pow_right₀ hAbad (hG.cardFilterLe N0)
  rw [hF4, hF2]
  have hsum0 : 0 ≤ ∑ a, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum0' : 0 ≤ ∑ a, ‖c' a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ (∏ v, A v) * (∑ a, ‖c' a‖ ^ 2) ^ 2 := htens
    _ ≤ Abad ^ nq N0 * (l ^ (2 * ε') * ∑ a, ‖c a‖ ^ 2) ^ 2 :=
        mul_le_mul hAprod (pow_le_pow_left₀ hsum0' hc' 2) (sq_nonneg _) (by positivity)
    _ = Abad ^ nq N0 * l ^ ε * (∑ a, ‖c a‖ ^ 2) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (l ^ (2 * ε')), ← Real.rpow_mul hl0.le]
        have : 2 * ε' * ((2 : ℕ) : ℝ) = ε := by rw [hε']; push_cast; ring
        rw [this]; ring
end ArtinGaloisProofs.FourthMomentBound
