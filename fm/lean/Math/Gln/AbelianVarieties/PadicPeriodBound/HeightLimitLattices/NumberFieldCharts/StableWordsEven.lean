import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.ScalarIndex

open Matrix NumberField
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype
variable {L : Type} [Field L] [NumberField L] {G P : Type} [Fintype G] [Fintype P]
variable {A : Arith} {dg : Degree A} {C : ℝ}

theorem field_even_plain (H : HtLaws dg C) {κ : Type} [Fintype κ] (S : A.M.Sub κ) (r : ℝ) (hr : 0 ≤ r)
    (hS : A.Word S) : |(Obj.plain S).len dg r - r * lg S| ≤ mu (card κ) := by
  classical
  have E1 : 1 ≤ Real.exp (2 * r) := Real.one_le_exp (by linarith)
  have v : ∀ x, (euc κ + Real.exp (2 * r) • normSqForm (1 : Matrix κ κ ℝ)) x =
      euc κ x + Real.exp (2 * r) * euc κ x := fun x => by
    change euc κ x + Real.exp (2 * r) * euc κ (_ *ᵥ x) = _
    rw [one_mulVec]
  have p : (euc κ + Real.exp (2 * r) • normSqForm (1 : Matrix κ κ ℝ)).PosDef :=
    posDef_add euclideanForm_posDef fun x => mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)
  have q := posDef_exp (euclideanForm_posDef (ι := κ)) (2 * r)
  have h1 := H.mono S _ _ 1 hS p q fun x => by
    rw [v]; change _ ≤ _ * (Real.exp (2 * r) * euc κ x)
    nlinarith [four_le_exp, mul_le_mul_of_nonneg_right E1 (euclideanForm_nonneg x), euclideanForm_nonneg x]
  have h2 := H.mono S _ _ 0 hS q p fun x => by
    rw [v, mul_zero, Real.exp_zero, one_mul]; change Real.exp (2 * r) * euc κ x ≤ _
    linarith [euclideanForm_nonneg x]
  rw [H.scale S _ r hS euclideanForm_posDef] at h1 h2
  have := length_le_mu S
  have := mu_nonneg (card κ)
  have e : (Obj.plain S).len dg r = HeightForForm dg S (euc κ + Real.exp (2 * r) • normSqForm (1 : Matrix κ κ ℝ)) -
    HeightForForm dg S (euc κ) := rfl
  rw [e, abs_le]; constructor <;> linarith

theorem near_exp {z : ℂ} {w : ℝ} (hw : 0 ≤ w) (h : ‖z - (Real.exp w : ℝ)‖ < 1 / 2) :
    Real.exp w / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * Real.exp w := by
  have := abs_norm_sub_norm_le z (Real.exp w : ℝ)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos w).le, abs_le] at this
  constructor <;> linarith [Real.one_le_exp hw]

theorem field_even (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (K : ChartLaws L) (σ : P → L →+* ℂ)
    (S : A.M.Sub (G × B L)) (r : ℝ) (hσ : Places σ) (hr : 0 ≤ r) (hS : A.Word S) (hs : Stable S) :
    |(redL σ S).len dg r - r * (2 * card P / card (B L)) * lg S| ≤ 3 * mu (card (G × B L)) := by
  classical
  obtain ⟨α, a1, a2⟩ := K.approx σ hσ (fun _ => (Real.exp r : ℝ)) (Real.exp 0) (1 / 2) (by norm_num)
  set ab : (L →+* ℂ) → Prop := fun τ => ∃ p, InfinitePlace.mk τ = InfinitePlace.mk (σ p) with hab
  set wt : (L →+* ℂ) → ℝ := fun τ => if ab τ then r else 0 with hwt
  have b : ∀ τ, Real.exp (wt τ) / 2 ≤ ‖τ α‖ ∧ ‖τ α‖ ≤ 2 * Real.exp (wt τ) := fun τ => by
    by_cases c : ab τ
    · rw [show wt τ = r from if_pos c]
      obtain ⟨p, hp⟩ := c
      rw [← InfinitePlace.apply, hp, InfinitePlace.apply]
      exact near_exp hr (a1 p)
    · rw [show wt τ = 0 from if_neg c]
      exact near_exp le_rfl (a2 τ fun p e => c ⟨p, e⟩)
  have hα : α ≠ 0 := by
    rintro rfl
    obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
    have := (b τ).1
    rw [map_zero, norm_zero] at this
    linarith [Real.exp_pos (wt τ)]
  have sw : ∑ τ, wt τ = 2 * (card P * r) := by
    have := sum_above hσ (fun _ => r) fun _ _ _ => rfl
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
    convert this
  have d0 : (0 : ℝ) < card (B L) := by exact_mod_cast card_B_pos (L := L)
  have ln : |Real.log |(Algebra.norm ℚ α : ℝ)| - 2 * (card P * r)| ≤ card (B L) := by
    rw [log_norm hα, ← sw, ← Finset.sum_sub_distrib, ← card_emb]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun τ _ => ?_).trans (by simp))
    have e0 := Real.exp_pos (wt τ)
    have l1 := Real.log_le_log (by positivity) (b τ).1
    have l2 := Real.log_le_log (by linarith [(b τ).1]) (b τ).2
    rw [Real.log_div e0.ne' two_ne_zero, Real.log_exp] at l1
    rw [Real.log_mul two_ne_zero e0.ne', Real.log_exp] at l2
    rw [abs_le]; constructor <;> linarith [Real.log_two_lt_d9]
  have v : ∀ x, (EmbeddingNormSqForm L G + Real.exp (2 * r) • normSqForm (embM σ G)) x =
      ∑ τ, (1 + if ab τ then Real.exp r ^ 2 / 2 else 0) * nsq τ x := fun x => by
    change EmbeddingNormSqForm L G x + Real.exp (2 * r) * euc _ (embM σ G *ᵥ x) = _
    have := sum_above hσ (fun τ => Real.exp r ^ 2 / 2 * nsq τ x) fun _ _ e => by rw [normSqAt_congr_infinitePlace e]
    rw [← Finset.mul_sum] at this
    simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    rw [embeddingForm_eq_sum_normSq, euclideanForm_embeddingMatrix_eq_sum_normSq, two_mul r, Real.exp_add]
    congr 1
    refine Eq.trans (by ring) (this.symm.trans ?_)
    convert rfl
  have kk : ∀ τ, (1 + if ab τ then Real.exp r ^ 2 / 2 else 0) ≤ 16 * ‖τ α‖ ^ 2 ∧
      ‖τ α‖ ^ 2 ≤ 16 * (1 + if ab τ then Real.exp r ^ 2 / 2 else 0) := fun τ => by
    obtain ⟨b1, b2⟩ := b τ
    have n0 := norm_nonneg (τ α)
    by_cases c : ab τ
    · rw [show wt τ = r from if_pos c] at b1 b2
      rw [if_pos c]
      have := Real.one_le_exp hr
      constructor <;> nlinarith
    · rw [show wt τ = 0 from if_neg c, Real.exp_zero] at b1 b2
      rw [if_neg c]
      constructor <;> nlinarith
  have e16 : (16 : ℝ) ≤ Real.exp (2 * 2) := by
    rw [show (2 * 2 : ℝ) = 2 * 1 + 2 * 1 by norm_num, Real.exp_add]; nlinarith [four_le_exp]
  have p : (EmbeddingNormSqForm L G + Real.exp (2 * r) • normSqForm (embM σ G)).PosDef :=
    posDef_add (K.pos G) fun x => mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)
  have q := posDef_pull4 F (K.pos G) (sc_inj (G := G) K hα)
  have h1 := H.mono S _ _ 2 hS p q fun x => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e16 (q.nonneg x))
    rw [v, pull_apply, embeddingForm_eq_sum_normSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [normSqAt_scalar_mulVec, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kk τ).1 (embeddingNormSq_nonneg τ x)
  have h2 := H.mono S _ _ 2 hS q p fun x => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e16 (p.nonneg x))
    rw [v, pull_apply, embeddingForm_eq_sum_normSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [normSqAt_scalar_mulVec, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kk τ).2 (embeddingNormSq_nonneg τ x)
  rw [ht_sc H K hS hs hα, field_index F T H K S α hS hs hα] at h1 h2
  have l0 := length_nonneg₂ S
  have l1 := length_le_mu S
  have h3 : |lg S * Real.log |(Algebra.norm ℚ α : ℝ)| / card (B L) - r * (2 * card P / card (B L)) * lg S| ≤ lg S := by
    rw [show lg S * Real.log |(Algebra.norm ℚ α : ℝ)| / card (B L) - r * (2 * card P / card (B L)) * lg S =
      lg S * ((Real.log |(Algebra.norm ℚ α : ℝ)| - 2 * (card P * r)) / card (B L)) by ring, abs_mul,
      abs_of_nonneg l0, abs_div, abs_of_pos d0]
    exact mul_le_of_le_one_right l0 ((div_le_one d0).2 ln)
  have e : (redL σ S).len dg r = HeightForForm dg S (EmbeddingNormSqForm L G + Real.exp (2 * r) • normSqForm (embM σ G)) - HeightForForm dg S (EmbeddingNormSqForm L G) := rfl
  rw [abs_le] at h3
  rw [e, abs_le]; constructor <;> linarith [h3.1, h3.2]

end HeightLimitLattices
