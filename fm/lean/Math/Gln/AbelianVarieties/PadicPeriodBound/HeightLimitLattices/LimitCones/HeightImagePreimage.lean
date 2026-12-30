import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.LimitLatticeStatements

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace HeightLimitLattices.Wa
open AbcFoundations FiniteLengthSystem

variable {A : Arith} {dg : Degree A} {C : ℝ} {ι : Type} [Fintype ι]

theorem subobject_length_le_card₂ (S : A.M.Sub ι) : lg S ≤ card ι := by
  have := length_strictMono.monotone (le_top : S ≤ ⊤)
  rwa [length_top_eq, A.mass, mul_one] at this

theorem ht_map (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} (hQ : Q.PosDef) {lo h : ℝ} (h0 : 0 ≤ h)
    (hlo : ∀ S : A.M.Sub ι, A.Word S → -lo ≤ HeightForForm dg S Q) (t : Matrix ι ι ℤ)
    (ht : ∀ x, Q (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * h) * Q x) {S : A.M.Sub ι} (hS : A.Word S) :
    HeightForForm dg (S.map (intCastMatrix₂ ℚ t) : A.M.Sub ι) Q ≤ HeightForForm dg S Q + lo + h * card ι + C * mu (card ι + card ι) := by
  have g := H.gate (intCastMatrix₂ ℚ t) S Q Q h hS hQ hQ ht
  have a := hlo (kerQ (intCastMatrix₂ ℚ t) S) (Arith.word_inf hS (Arith.word_comap _ Arith.word_bot))
  have b := T.int t S hS
  have c := mul_le_mul_of_nonneg_left (subobject_length_le_card₂ (S.map (intCastMatrix₂ ℚ t) : A.M.Sub ι)) h0
  linarith [b.1, b.2]

theorem ht_back [DecidableEq ι] (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} (hQ : Q.PosDef) {lo h : ℝ}
    (h0 : 0 ≤ h) (hlo : ∀ S : A.M.Sub ι, A.Word S → -lo ≤ HeightForForm dg S Q) (t : Matrix ι ι ℤ) (p : Matrix ι ι ℚ)
    (hp : p * intCastMatrix₂ ℚ t = 1) (ht : ∀ x, Q (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * h) * Q x) {S : A.M.Sub ι}
    (hS : A.Word S) : HeightForForm dg S Q ≤ HeightForForm dg (S.map (intCastMatrix₂ ℚ t) : A.M.Sub ι) Q + HeightForForm dg (⊤ : A.M.Sub ι) Q + lo +
      (h + 1) * card ι + 3 * C * mu (3 * card ι) := by
  have hS1 : A.Word (S.map (intCastMatrix₂ ℚ t) : A.M.Sub ι) := Arith.word_map _ hS
  have hR := Arith.word_osum_of_word (Arith.word_top (A := A) (ι := ι)) hS1
  have e1 : intCastMatrix₂ ℚ (fromCols t (-1 : Matrix ι ι ℤ)) = fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [intCastMatrix₂, one_apply]
  have e2 : intCastMatrix₂ ℚ (fromRows (1 : Matrix ι ι ℤ) t) = fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t) := by
    ext (i | i) j <;> simp [intCastMatrix₂, one_apply]
  have r1 : re (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ)) = fromCols (re (intCastMatrix₂ ℚ t)) (-1) := by
    ext i (j | j) <;> simp [re, one_apply, apply_ite (fun q : ℚ => (q : ℝ))]
  have r2 : re (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t)) = fromRows 1 (re (intCastMatrix₂ ℚ t)) := by
    ext (i | i) j <;> simp [re, one_apply, apply_ite (fun q : ℚ => (q : ℝ))]
  have hQ2 := posDef_orthogonalSumForm hQ hQ
  have g := H.gate (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ)) _ (orthogonalSumForm Q Q) Q (h + 1) hR hQ2 hQ (fun x => by
    rw [r1, fromCols_mulVec, neg_mulVec, one_mulVec, ← sub_eq_add_neg, orthogonalSumForm_apply]
    refine (sub_le_two hQ.nonneg _ _).trans ?_
    have a := ht (x ∘ Sum.inl)
    have b : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
    have c : 2 * Real.exp (2 * h) ≤ Real.exp (2 * (h + 1)) := by
      rw [mul_add, Real.exp_add]
      nlinarith [Real.add_one_le_exp (2 * (1 : ℝ))]
    have d := hQ.nonneg (x ∘ Sum.inl)
    have e := hQ.nonneg (x ∘ Sum.inr)
    change _ ≤ _ * (Q (x ∘ Sum.inl) + Q (x ∘ Sum.inr))
    nlinarith)
  have hK : kerQ (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ)) (Arith.subDirectSum ⊤ (S.map (intCastMatrix₂ ℚ t) : A.M.Sub ι)) =
      S.map (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t)) := by
    refine PP.Sub.ext fun x => ⟨fun ⟨⟨_, y, hy, e⟩, hx⟩ => ⟨y, hy, ?_⟩, ?_⟩
    · have hx' : act A.M.W (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ)) x = 0 := hx
      rw [act_fromCols, act_neg, act_one, add_neg_eq_zero] at hx'
      have e' : act A.M.W (intCastMatrix₂ ℚ t) y = fun k => x (.inr k) := e
      have : y = fun i => x (.inl i) := by
        have := congrArg (act A.M.W p) (e'.trans hx'.symm)
        rwa [act_act, act_act, hp, act_one, act_one] at this
      rw [act_fromRows, act_one, e', this]
      ext (i | i) <;> rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨trivial, y, hy, ?_⟩, ?_⟩
      · rw [act_fromRows]; rfl
      · change act A.M.W (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ)) _ = 0
        rw [act_act, fromCols_mul_fromRows]
        simp
  rw [hK] at g
  have hinj : Function.Injective (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t)).mulVec := fun x y e => by
    simp only [fromRows_mulVec, one_mulVec] at e
    exact funext fun i => congrFun e (.inl i)
  have i := (abs_le.1 (H.inj _ S (orthogonalSumForm Q Q) hS hQ2 hinj)).2
  have s := T.split (fromRows (1 : Matrix ι ι ℤ) t) (fromCols 1 0) S hS (by simp [fromCols_mul_fromRows])
  rw [e2] at s
  have hle : ∀ x, Q x ≤ pull (re (fromRows (1 : Matrix ι ι ℚ) (intCastMatrix₂ ℚ t))) (orthogonalSumForm Q Q) x := fun x => by
    rw [pull_apply, r2, fromRows_mulVec, one_mulVec, orthogonalSumForm_apply]
    exact le_add_of_nonneg_right (hQ.nonneg _)
  have m := H.mono S Q _ 0 hS hQ (fun x hx => (hQ x hx).trans_le (hle x)) (fun x => by simpa using hle x)
  have o := (abs_le.1 (H.osum ⊤ _ Q Q Arith.word_top hS1 hQ hQ)).2
  have b := T.int (fromCols t (-1 : Matrix ι ι ℤ)) _ hR
  rw [e1] at b
  have a := hlo _ (Arith.word_map (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ)) hR)
  have c := mul_le_mul_of_nonneg_left (subobject_length_le_card₂ ((Arith.subDirectSum ⊤ (S.map (intCastMatrix₂ ℚ t) : A.M.Sub ι)).map
    (fromCols (intCastMatrix₂ ℚ t) (-1 : Matrix ι ι ℚ)) : A.M.Sub ι)) (show 0 ≤ h + 1 by linarith)
  have hC : 0 ≤ C := zero_le_one.trans H.one_le
  have m1 := mul_le_mul_of_nonneg_left (mu_mono (show card (ι ⊕ ι) + card ι ≤ 3 * card ι by simp; omega)) hC
  have m2 := mul_le_mul_of_nonneg_left (mu_mono (show card ι + card (ι ⊕ ι) ≤ 3 * card ι by simp; omega)) hC
  have m3 := mul_le_mul_of_nonneg_left (mu_mono (show card ι + card ι ≤ 3 * card ι by omega)) hC
  simp only [Arith.subDirectSum] at *
  linarith [b.1, b.2]

variable {L : Type} [Field L] [NumberField L] {G : Type} [Fintype G]

theorem embeddingForm_ratMatrix_mulVec_le (q : Matrix G G L) {c : ℝ} (hq : ∀ g g' (σ : L →+* ℂ), ‖σ (q g g')‖ ≤ c) (x) :
    EmbeddingNormSqForm L G (re (ratM q) *ᵥ x) ≤ (card G * c) ^ 2 * EmbeddingNormSqForm L G x := by
  rw [QL_apply, QL_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [eval_rationalMatrix_mulVec]
  have : ∀ g, ‖(q.map τ *ᵥ ev τ x) g‖ ^ 2 ≤ c ^ 2 * (card G * ∑ g', ‖ev τ x g'‖ ^ 2) := fun g => by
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

theorem int_mat (K : ChartLaws L) (q : Matrix G G L) {a b : ℝ} (hG : (card G : ℝ) ≤ Real.exp a)
    (hq : ∀ g g', IsIntegral ℤ (q g g') ∧ ∀ σ : L →+* ℂ, ‖σ (q g g')‖ ≤ Real.exp b) :
    ∃ t : Matrix _ _ ℤ, ratM q = intCastMatrix₂ ℚ t ∧
      ∀ x, EmbeddingNormSqForm L G (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * (a + b)) * EmbeddingNormSqForm L G x := by
  obtain ⟨t, ht⟩ := K.rat_int (G := G) (G' := G) (fun g g' => (⟨q g g', (hq g g').1⟩ : 𝓞 L))
  refine ⟨t, ht, fun x => ?_⟩
  have ht' : ratM q = intCastMatrix₂ ℚ t := ht
  rw [← ht']
  refine (embeddingForm_ratMatrix_mulVec_le q (fun g g' => (hq g g').2) x).trans (mul_le_mul_of_nonneg_right ?_ ((K.pos G).nonneg x))
  rw [mul_comm 2, Real.exp_mul, Real.rpow_two, Real.exp_add]
  gcongr

end HeightLimitLattices.Wa
