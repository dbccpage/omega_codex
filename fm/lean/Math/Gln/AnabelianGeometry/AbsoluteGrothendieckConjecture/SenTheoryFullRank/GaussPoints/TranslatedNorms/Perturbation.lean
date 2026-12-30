import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.FiniteOverSubfield

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset

noncomputable section

section Generic

variable {L : Type*} [Field L] {w : AbsoluteValue L ℝ}

theorem absValue_prod_sub_prod_lt (hw : isUltrametricAbsoluteValue w) {ι : Type*} (s : Finset ι) (f g : ι → L)
    (h : ∀ i ∈ s, w (f i - g i) < w (g i)) : w (∏ i ∈ s, f i - ∏ i ∈ s, g i) < w (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj' := h j (Finset.mem_insert_self j s)
    have hgj : 0 < w (g j) := lt_of_le_of_lt (w.nonneg _) hj'
    have hfeq : w (∏ i ∈ s, f i) = w (∏ i ∈ s, g i) := by
      have := isUltrametricAbsoluteValue_eq hw hs
      rwa [sub_add_cancel] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        (f j - g j) * ∏ i ∈ s, f i + g j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [e, map_mul]
    refine lt_of_le_of_lt (hw _ _) (max_lt ?_ ?_)
    · rw [map_mul, hfeq]
      rcases (w.nonneg (∏ i ∈ s, g i)).eq_or_lt with h0 | h0
      · exact absurd hs (by rw [← h0]; exact not_lt.2 (w.nonneg _))
      · exact mul_lt_mul_of_pos_right hj' h0
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left hs hgj

theorem absValue_pow_sub_pow_lt (hw : isUltrametricAbsoluteValue w) {a b : L} (h : w (b - a) < w a) (k : ℕ) :
    w (b ^ k - a ^ k) < w (a ^ k) := by
  have := absValue_prod_sub_prod_lt hw (Finset.range k) (fun _ => b) (fun _ => a) (fun _ _ => h)
  simpa using this

theorem frac_close (hw : isUltrametricAbsoluteValue w) (a b : L) (hb : b ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε > 0, ∀ a' b', w (a' - a) ≤ ε → w (b' - b) ≤ ε → w (a' / b' - a / b) < τ := by
  have hwb : 0 < w b := w.pos hb
  set M := max (w a) (w b) + 1 with hM
  have hM0 : 0 < M := by have := le_max_right (w a) (w b); linarith
  refine ⟨min (w b / 2) (τ * w b ^ 2 / (2 * M)), lt_min (by linarith)
    (div_pos (mul_pos hτ (pow_pos hwb 2)) (by linarith)), fun a' b' ha hb' => ?_⟩
  have hε1 : w (b' - b) < w b := lt_of_le_of_lt hb' (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hwb' : w b' = w b := by
    have := isUltrametricAbsoluteValue_eq hw hε1
    rwa [sub_add_cancel] at this
  have hb'0 : b' ≠ 0 := by intro h0; rw [h0, map_zero] at hwb'; linarith
  have e : a' / b' - a / b = ((a' - a) * b - a * (b' - b)) / (b' * b) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hwb', div_lt_iff₀ (mul_pos hwb hwb)]
  have hε2 := min_le_right (w b / 2) (τ * w b ^ 2 / (2 * M))
  have h1 : w ((a' - a) * b) ≤ τ * w b ^ 2 / (2 * M) * M := by
    rw [map_mul]
    refine mul_le_mul (ha.trans hε2) (le_trans (le_max_right _ _) (by linarith)) (w.nonneg _)
      (div_nonneg (mul_nonneg hτ.le (pow_nonneg hwb.le 2)) (by linarith))
  have h2 : w (-(a * (b' - b))) ≤ τ * w b ^ 2 / (2 * M) * M := by
    rw [AbsoluteValue.map_neg, map_mul, mul_comm]
    refine mul_le_mul (hb'.trans hε2) (le_trans (le_max_left _ _) (by linarith)) (w.nonneg _)
      (div_nonneg (mul_nonneg hτ.le (pow_nonneg hwb.le 2)) (by linarith))
  have h3 := hw ((a' - a) * b) (-(a * (b' - b)))
  rw [← sub_eq_add_neg] at h3
  have h4 : τ * w b ^ 2 / (2 * M) * M = τ * (w b * w b) / 2 := by field_simp
  have : w ((a' - a) * b - a * (b' - b)) ≤ τ * (w b * w b) / 2 :=
    h3.trans (max_le (h1.trans h4.le) (h2.trans h4.le))
  have : 0 < τ * (w b * w b) := mul_pos hτ (mul_pos hwb hwb)
  linarith

theorem exists_pos_le_of_forall_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ η > 0, ∀ i, η ≤ f i := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne f, (Finset.lt_inf'_iff hne).2 fun i _ => hf i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  · refine ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩

theorem mono_pert (hw : isUltrametricAbsoluteValue w) {ι K : Type*} [Fintype ι] [NormedCommRing K]
    (κ : K →+* L) (hκ : ∀ c, w (κ c) = ‖c‖)
    (A : MvPolynomial ι K) (a b : ι → L)
    (hmono : ∀ n, ‖A.coeff n‖ * ∏ i, w (a i) ^ n i ≤ w (MvPolynomial.eval₂ κ a A))
    (hclose : ∀ i, w (b i - a i) < w (a i)) :
    w (MvPolynomial.eval₂ κ b A) = w (MvPolynomial.eval₂ κ a A) := by
  classical
  by_cases hA : A = 0
  · rw [hA]; simp
  obtain ⟨n0, hn0⟩ := MvPolynomial.ne_zero_iff.1 hA
  have ha0 : ∀ i, 0 < w (a i) := fun i => lt_of_le_of_lt (w.nonneg _) (hclose i)
  have hprod : ∀ n : ι →₀ ℕ, w (∏ i, a i ^ n i) = ∏ i, w (a i) ^ n i := fun n => by
    rw [map_prod]; simp [map_pow]
  set M := w (MvPolynomial.eval₂ κ a A)
  have hMpos : 0 < M := by
    have h1 := hmono n0
    have h2 : 0 < ‖A.coeff n0‖ := norm_pos_iff.2 hn0
    have h3 : 0 < ∏ i, w (a i) ^ n0 i := Finset.prod_pos fun i _ => pow_pos (ha0 i) _
    exact lt_of_lt_of_le (mul_pos h2 h3) h1
  have hev : ∀ c : ι → L, MvPolynomial.eval₂ κ c A =
      ∑ n ∈ A.support, κ (A.coeff n) * ∏ i, c i ^ n i := by
    intro c
    rw [MvPolynomial.eval₂_eq']
  have hdiff : w (MvPolynomial.eval₂ κ b A - MvPolynomial.eval₂ κ a A) < M := by
    rw [hev, hev, ← Finset.sum_sub_distrib]
    refine isUltrametricAbsoluteValue_sum_lt hw _ _ hMpos fun n hn => ?_
    rw [← mul_sub, map_mul, hκ]
    have hc : 0 < ‖A.coeff n‖ := norm_pos_iff.2 (MvPolynomial.mem_support_iff.1 hn)
    have hp := absValue_prod_sub_prod_lt hw Finset.univ (fun i => b i ^ n i) (fun i => a i ^ n i)
      fun i _ => absValue_pow_sub_pow_lt hw (hclose i) (n i)
    rw [hprod] at hp
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hp hc) (hmono n)
  have := isUltrametricAbsoluteValue_eq hw hdiff
  rwa [sub_add_cancel] at this

end Generic

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem polydiscEval_cont (P : liePolyRing S) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ dz : lieVarIndex S → closedGaussVariableField S, (∀ x, ‖((dz x : closedGaussVariableField S) : Cp)‖ ≤ η) →
      polydiscPolyGauss S (polydiscEval S dz P - polydiscEval S 0 P) ≤ ε := by
  induction P using MvPolynomial.induction_on generalizing ε with
  | C c =>
    refine ⟨1, one_pos, fun dz _ => ?_⟩
    rw [polydiscEval_C₂, polydiscEval_C₂, sub_self, (polydiscPolyGauss_eq_zero S 0).2 rfl]
    exact hε.le
  | add f g hf hg =>
    obtain ⟨η1, h1, hf'⟩ := hf hε
    obtain ⟨η2, h2, hg'⟩ := hg hε
    refine ⟨min η1 η2, lt_min h1 h2, fun dz hdz => ?_⟩
    have e : polydiscEval S dz (f + g) - polydiscEval S 0 (f + g) =
        (polydiscEval S dz f - polydiscEval S 0 f) + (polydiscEval S dz g - polydiscEval S 0 g) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact (polydiscPolyGauss_add S _ _).trans (max_le (hf' dz fun x => (hdz x).trans (min_le_left _ _))
      (hg' dz fun x => (hdz x).trans (min_le_right _ _)))
  | mul_X f x hf =>
    set B := polydiscPolyGauss S (lieVarImage S x) + 1 with hB
    have hB0 : 0 < B := by have := polydiscPolyGauss_nonneg S (lieVarImage S x); linarith
    obtain ⟨η1, h1, hf'⟩ := hf (div_pos hε hB0)
    set F0 := polydiscPolyGauss S (polydiscEval S 0 f) + 1 with hF0
    have hF00 : 0 < F0 := by have := polydiscPolyGauss_nonneg S (polydiscEval S 0 f); linarith
    refine ⟨min (min η1 1) (ε / F0), lt_min (lt_min h1 one_pos) (div_pos hε hF00), fun dz hdz => ?_⟩
    have hdz1 : ∀ y, ‖((dz y : closedGaussVariableField S) : Cp)‖ ≤ η1 :=
      fun y => (hdz y).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hdz2 : ∀ y, ‖((dz y : closedGaussVariableField S) : Cp)‖ ≤ 1 :=
      fun y => (hdz y).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hdz3 : ∀ y, ‖((dz y : closedGaussVariableField S) : Cp)‖ ≤ ε / F0 :=
      fun y => (hdz y).trans (min_le_right _ _)
    have e : polydiscEval S dz (f * MvPolynomial.X x) - polydiscEval S 0 (f * MvPolynomial.X x) =
        (polydiscEval S dz f - polydiscEval S 0 f) *
          (lieVarImage S x + MvPolynomial.C ((dz x : closedGaussVariableField S) : Cp)) +
        polydiscEval S 0 f * MvPolynomial.C ((dz x : closedGaussVariableField S) : Cp) := by
      rw [map_mul, map_mul, polydiscEval_X, polydiscEval_X]
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, add_zero]
      ring
    rw [e]
    refine (polydiscPolyGauss_add S _ _).trans (max_le ?_ ?_)
    · rw [polydiscPolyGauss_mul]
      have hbase : polydiscPolyGauss S (lieVarImage S x + MvPolynomial.C ((dz x : closedGaussVariableField S) : Cp)) ≤ B := by
        refine (polydiscPolyGauss_add S _ _).trans (max_le (by linarith) ?_)
        rw [polydiscPolyGauss_C]
        have := hdz2 x
        have := polydiscPolyGauss_nonneg S (lieVarImage S x)
        linarith
      calc _ ≤ ε / B * B := mul_le_mul (hf' dz hdz1) hbase (polydiscPolyGauss_nonneg S _)
            (div_nonneg hε.le hB0.le)
        _ = ε := div_mul_cancel₀ ε hB0.ne'
    · rw [polydiscPolyGauss_mul, polydiscPolyGauss_C]
      calc _ ≤ F0 * (ε / F0) := mul_le_mul (by linarith) (hdz3 x) (norm_nonneg _) hF00.le
        _ = ε := mul_div_cancel₀ ε hF00.ne'

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
