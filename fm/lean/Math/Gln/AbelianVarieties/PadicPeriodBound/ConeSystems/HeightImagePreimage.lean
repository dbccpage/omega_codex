import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemLemmas
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.Grading

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical
namespace GK
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem ht_map (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} {Q' : Form κ} (hQ : Q.PosDef) (hQ' : Q'.PosDef) {lo h : ℝ}
    (hlo : ∀ S : A.M.Sub ι, A.Word S → -lo ≤ HeightForForm dg S Q) (t : Matrix κ ι ℤ)
    (ht : ∀ x, Q' (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * h) * Q x) {S : A.M.Sub ι} (hS : A.Word S) :
    HeightForForm dg (S.map (intCastMatrix₂ ℚ t) : A.M.Sub κ) Q' ≤ HeightForForm dg S Q + lo + h * lg (S.map (intCastMatrix₂ ℚ t) : A.M.Sub κ) + C * mu (card ι + card κ) := by
  have g := H.gate (intCastMatrix₂ ℚ t) S Q Q' h hS hQ hQ' ht
  have a := hlo (kerQ (intCastMatrix₂ ℚ t) S) (Arith.word_inf hS (Arith.word_comap _ Arith.word_bot))
  have b := T.int t S hS
  linarith [b.1, b.2]
theorem ht_comap (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} {Q' : Form κ} (hQ : Q.PosDef) (hQ' : Q'.PosDef) {lo h : ℝ}
    (h0 : 0 ≤ h) (hlo : ∀ S : A.M.Sub κ, A.Word S → -lo ≤ HeightForForm dg S Q') (t : Matrix κ ι ℤ)
    (ht : ∀ x, Q' (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * h) * Q x) {S : A.M.Sub κ} (hS1 : A.Word S) :
    HeightForForm dg (S.comap (intCastMatrix₂ ℚ t) : A.M.Sub ι) Q ≤ HeightForForm dg S Q' + HeightForForm dg (⊤ : A.M.Sub ι) Q + lo +
      (h + 1) * card κ + 3 * (C * mu (2 * (card ι + card κ))) := by
  have hS : A.Word (S.comap (intCastMatrix₂ ℚ t) : A.M.Sub ι) := Arith.word_comap _ hS1
  have hR := Arith.word_osum_of_word (Arith.word_top (A := A) (ι := ι)) hS1
  have e1 : intCastMatrix₂ ℚ (fromCols t (-1 : Matrix κ κ ℤ)) = fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ) := by
    ext i (j | j) <;> simp [intCastMatrix₂, one_apply]
  have e2 : intCastMatrix₂ ℚ (fromRows (1 : Matrix ι ι ℤ) t) = fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t) := by
    ext (i | i) j <;> simp [intCastMatrix₂, one_apply]
  have r1 : re (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ)) = fromCols (re (intCastMatrix₂ ℚ t)) (-1) := by
    ext i (j | j) <;> simp [re, one_apply, apply_ite (fun q : ℚ => (q : ℝ))]
  have r2 : re (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t)) = fromRows 1 (re (intCastMatrix₂ ℚ t)) := by
    ext (i | i) j <;> simp [re, one_apply, apply_ite (fun q : ℚ => (q : ℝ))]
  have hQ2 := posDef_orthogonalSumForm hQ hQ'
  have g := H.gate (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ)) _ (orthogonalSumForm Q Q') Q' (h + 1) hR hQ2 hQ' (fun x => by
    rw [r1, fromCols_mulVec, neg_mulVec, one_mulVec, ← sub_eq_add_neg, orthogonalSumForm_apply]
    refine (sub_le_two hQ'.nonneg _ _).trans ?_
    have a := ht (x ∘ Sum.inl)
    have b : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
    have c : 2 * Real.exp (2 * h) ≤ Real.exp (2 * (h + 1)) := by
      rw [mul_add, Real.exp_add]
      nlinarith [Real.add_one_le_exp (2 * (1 : ℝ))]
    have d := hQ.nonneg (x ∘ Sum.inl)
    have e := hQ'.nonneg (x ∘ Sum.inr)
    change _ ≤ _ * (Q (x ∘ Sum.inl) + Q' (x ∘ Sum.inr))
    nlinarith)
  have hK : kerQ (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ)) (Arith.subDirectSum ⊤ S) =
      (S.comap (intCastMatrix₂ ℚ t) : A.M.Sub ι).map (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t)) := by
    refine PP.Sub.ext fun x => ⟨fun ⟨⟨_, hy⟩, hx⟩ => ?_, ?_⟩
    · have hx' : act A.M.W (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ)) x = 0 := hx
      rw [act_fromCols, act_neg, act_one, add_neg_eq_zero] at hx'
      refine ⟨fun i => x (.inl i), Sub.mem_comap.2 (hx' ▸ hy), ?_⟩
      rw [act_fromRows, act_one, hx']
      ext (i | i) <;> rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨trivial, by rw [act_fromRows]; exact hy⟩, ?_⟩
      change act A.M.W (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ)) _ = 0
      rw [act_act, fromCols_mul_fromRows]
      simp
  rw [hK] at g
  have hinj : Function.Injective (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t)).mulVec := fun x y e => by
    simp only [fromRows_mulVec, one_mulVec] at e
    exact funext fun i => congrFun e (.inl i)
  have i := (abs_le.1 (H.inj _ _ (orthogonalSumForm Q Q') hS hQ2 hinj)).2
  have s := T.split (fromRows (1 : Matrix ι ι ℤ) t) (fromCols 1 0) _ hS (by simp [fromCols_mul_fromRows])
  rw [e2] at s
  have hle : ∀ x, Q x ≤ pull (re (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t))) (orthogonalSumForm Q Q') x := fun x => by
    rw [pull_apply, r2, fromRows_mulVec, one_mulVec, orthogonalSumForm_apply]
    exact le_add_of_nonneg_right (hQ'.nonneg _)
  have m := H.mono _ Q _ 0 hS hQ (fun x hx => (hQ x hx).trans_le (hle x)) (fun x => by simpa using hle x)
  have o := (abs_le.1 (H.osum ⊤ _ Q Q' Arith.word_top hS1 hQ hQ')).2
  have b := T.int (fromCols t (-1 : Matrix κ κ ℤ)) _ hR
  rw [e1] at b
  have a := hlo _ (Arith.word_map (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ)) hR)
  have c := mul_le_mul_of_nonneg_left (Wa.subobject_length_le_card₂ ((Arith.subDirectSum ⊤ S).map
    (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix κ κ ℚ)) : A.M.Sub κ)) (show 0 ≤ h + 1 by linarith)
  have hC : 0 ≤ C := zero_le_one.trans H.one_le
  have m1 := mul_le_mul_of_nonneg_left (mu_mono (show card (ι ⊕ κ) + card κ ≤ 2 * (card ι + card κ) by simp; omega)) hC
  have m2 := mul_le_mul_of_nonneg_left (mu_mono (show card ι + card (ι ⊕ κ) ≤ 2 * (card ι + card κ) by simp; omega)) hC
  have m3 := mul_le_mul_of_nonneg_left (mu_mono (show card ι + card κ ≤ 2 * (card ι + card κ) by omega)) hC
  simp only [Arith.subDirectSum] at *
  linarith [b.1, b.2]

variable {L : Type} [Field L] [NumberField L] {c H h : ℝ}
theorem embeddingForm_ratMatrix_mulVec_le (q : Matrix κ ι L) (hq : ∀ g g' (σ : L →+* ℂ), ‖σ (q g g')‖ ≤ c) (x) :
    EmbeddingNormSqForm L κ (re (ratM q) *ᵥ x) ≤ card κ * card ι * c ^ 2 * EmbeddingNormSqForm L ι x := by
  rw [QL_apply, QL_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [eval_rationalMatrix_mulVec]
  have : ∀ g, ‖(q.map τ *ᵥ ev τ x) g‖ ^ 2 ≤ c ^ 2 * (card ι * ∑ g', ‖ev τ x g'‖ ^ 2) := fun g => by
    have a : ‖(q.map τ *ᵥ ev τ x) g‖ ≤ c * ∑ g', ‖ev τ x g'‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g' _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hq g g' τ) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := Finset.univ)) (sq_nonneg _)
  refine (Finset.sum_le_sum fun g _ => this g).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
theorem int_mat (K : ChartLaws L) (b : Wa.Bud L ι c H) (b' : Wa.Bud L κ c H) {θ : Matrix κ ι (𝓞 L)} (s : HasEntriesOfHouseLe h θ) :
    ∃ t : Matrix _ _ ℤ, ratM (up θ) = intCastMatrix₂ ℚ t ∧ ∀ x, EmbeddingNormSqForm L κ (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * (h + c * H)) * EmbeddingNormSqForm L ι x := by
  obtain ⟨t, ht⟩ := K.rat_int θ
  refine ⟨t, ht, fun x => ?_⟩
  rw [← ht]
  refine (embeddingForm_ratMatrix_mulVec_le _ s x).trans (mul_le_mul_of_nonneg_right ?_ ((K.pos ι).nonneg x))
  rw [show 2 * (h + c * H) = c * H + c * H + (h + h) by ring, Real.exp_add, Real.exp_add, Real.exp_add, _root_.sq]
  have := b.card_le; have := b'.card_le
  gcongr
theorem mu2 (b : Wa.Bud L ι c H) (b' : Wa.Bud L κ c H) :
    mu (2 * (card (ι × B L) + card (κ × B L))) ≤ 16 * (c * (H * card (ι × B L)) + c * (H * card (κ × B L))) := by
  have := mul_nonneg b.cH (Nat.cast_nonneg (card (ι × B L))); have := mul_nonneg b.cH (Nat.cast_nonneg (card (κ × B L)))
  rcases le_total (card (ι × B L)) (card (κ × B L)) with l | l
  · linarith [b'.mu_le' (n := 2 * (card (ι × B L) + card (κ × B L))) (by omega)]
  · linarith [b.mu_le' (n := 2 * (card (ι × B L) + card (κ × B L))) (by omega)]
theorem directSum_eq_extension (x : ι → A.M.Sub Unit) : (HarderNarasimhan.directSumSub fun p => x p.1 : A.M.Sub (ι × B L)) = ext L (HarderNarasimhan.directSumSub x) := Sub.ext fun v =>
  (mem_subobjectDirectSum_iff (W := A.toLeveledPartitionPartyModel)).trans ⟨fun a => Sub.mem_pi.2 fun y => (mem_subobjectDirectSum_iff (W := A.toLeveledPartitionPartyModel)).2 fun g => a (g, y),
    fun a p => (mem_subobjectDirectSum_iff (W := A.toLeveledPartitionPartyModel)).1 (Sub.mem_pi.1 a p.2) p.1⟩
variable (T : TauLaws dg) (H' : HtLaws dg C) (F : FieldLaws dg C L) (K : ChartLaws L) (b : Wa.Bud L ι c H) (b' : Wa.Bud L κ c H)
include T H' F b
theorem height_restriction_le {x : ι → A.M.Sub Unit} (s : ∀ a, x a ∈ A.steps) : A.Word (HarderNarasimhan.directSumSub fun p => x p.1 : A.M.Sub (ι × B L)) ∧
    HeightForForm dg (HarderNarasimhan.directSumSub fun p => x p.1 : A.M.Sub (ι × B L)) (EmbeddingNormSqForm L ι) ≤ (1 + C * (2 * c)) * (H * card (ι × B L)) := by
  have w : ∀ a, A.Word (x a) := fun a => Arith.word_step (s a)
  have w' : A.Word (HarderNarasimhan.directSumSub x : A.M.Sub ι) := by
    rw [subobjectDirectSum_eq_pi_map (W := A.toLeveledPartitionPartyModel)]; exact Arith.word_map _ (Arith.word_pi w)
  rw [directSum_eq_extension]
  refine ⟨Arith.word_pi fun _ => w', b.upper (zero_le_one.trans H'.one_le) F _ w' ?_⟩
  rw [T.deg_dsum x w]
  refine le_trans (by simp) (Finset.sum_le_sum fun a _ => le_trans (show (-1 : ℝ) ≤ _ from ?_) (T.deg_step _ (s a)))
  linarith [Real.log_two_lt_d9]
include K b'
theorem mapL {θ : Matrix κ ι (𝓞 L)} (s : HasEntriesOfHouseLe h θ) {S : A.M.Sub (ι × B L)} (w : A.Word S) :
    HeightForForm dg (S.map (ratM (up θ)) : A.M.Sub _) (EmbeddingNormSqForm L κ) ≤ HeightForForm dg S (EmbeddingNormSqForm L ι) + h * lg (S.map (ratM (up θ)) : A.M.Sub _) +
      19 * C * c * (H * card (ι × B L) + H * card (κ × B L)) := by
  obtain ⟨t, e, ht⟩ := int_mat K b b' s
  have C0 := zero_le_one.trans H'.one_le
  have a := ht_map T H' (K.pos _) (K.pos _) (b.lower C0 F) t ht w
  have m := mul_le_mul_of_nonneg_left ((mu_mono (Nat.le_mul_of_pos_left _ two_pos)).trans (mu2 b b')) C0
  have l := mul_le_mul_of_nonneg_left (Wa.subobject_length_le_card₂ (S.map (intCastMatrix₂ ℚ t) : A.M.Sub _)) b.cH
  have p := mul_nonneg b.cH (Nat.cast_nonneg (card (ι × B L))); have p' := mul_nonneg b.cH (Nat.cast_nonneg (card (κ × B L)))
  rw [e]
  nlinarith [mul_nonneg C0 p, mul_nonneg C0 p', mul_le_mul_of_nonneg_right H'.one_le p']
theorem height_comap_le₂ {θ : Matrix κ ι (𝓞 L)} (s : HasEntriesOfHouseLe h θ) (h0 : 0 ≤ h) {S : A.M.Sub (κ × B L)} (w : A.Word S) :
    HeightForForm dg (S.comap (ratM (up θ)) : A.M.Sub _) (EmbeddingNormSqForm L ι) ≤ HeightForForm dg S (EmbeddingNormSqForm L κ) + h * card (κ × B L) +
      (51 * C * c + 1) * (H * card (ι × B L) + H * card (κ × B L)) := by
  obtain ⟨t, e, ht⟩ := int_mat K b b' s
  have C0 := zero_le_one.trans H'.one_le
  have a := ht_comap T H' (K.pos _) (K.pos _) (add_nonneg h0 b.cH) (b'.lower C0 F) t ht w
  have m := mul_le_mul_of_nonneg_left (mu2 b b') C0
  have u := (height_restriction_le T H' F b fun _ => A.top_mem_steps).2
  rw [subobjectDirectSum_top (W := A.toLeveledPartitionPartyModel)] at u
  have p := mul_nonneg b.cH (Nat.cast_nonneg (card (ι × B L))); have p' := mul_nonneg b.cH (Nat.cast_nonneg (card (κ × B L)))
  rw [e]
  nlinarith [mul_nonneg C0 p, mul_nonneg C0 p', mul_le_mul_of_nonneg_right H'.one_le p', b'.m_le]
end GK

end PeriodBoundConeSystems
