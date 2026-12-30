import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.MatrixHeight

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ] {dg : Degree A}

theorem matrixHeight_le_height (F : FormLaws) (T : TauLaws dg) {S : A.M.Sub ι} {Q : Form ι} (hS : A.Word S) (hQ : Q.PosDef)
    {g : Matrix ι ι ℚ} (hg : Function.Injective g.mulVec) (h : ∀ x, euc ι (re g *ᵥ x) ≤ Q x) :
    hv dg g S ≤ HeightForForm dg S Q := by
  obtain ⟨g0, h0, h1⟩ := F.approx Q hQ
  refine le_csSup ⟨hv dg g0 S + 2 * mu (card ι + card ι), ?_⟩ ⟨g, hg, h, rfl⟩
  rintro _ ⟨u, hu, h2, rfl⟩
  exact matrixHeight_le_matrixHeight_add dg F T hu h0 (fun x => (h2 x).trans (h1 x).2) hS
theorem Ht_le_of (F : FormLaws) {S : A.M.Sub ι} {Q : Form ι} (hQ : Q.PosDef) {c : ℝ}
    (h : ∀ g : Matrix ι ι ℚ, Function.Injective g.mulVec → (∀ x, euc ι (re g *ᵥ x) ≤ Q x) → hv dg g S ≤ c) :
    HeightForForm dg S Q ≤ c := by
  obtain ⟨g0, h0, h1⟩ := F.approx Q hQ
  refine csSup_le ⟨_, g0, h0, fun x => (h1 x).1, rfl⟩ ?_
  rintro _ ⟨u, hu, h2, rfl⟩
  exact h u hu h2
theorem height_le_matrixHeight_add (F : FormLaws) (T : TauLaws dg) {S : A.M.Sub ι} {Q : Form ι} (hS : A.Word S) (hQ : Q.PosDef)
    {g : Matrix ι ι ℚ} (h : ∀ x, Q x ≤ 4 * euc ι (re g *ᵥ x)) : HeightForForm dg S Q ≤ hv dg g S + 8 * mu (card ι) := by
  have hg : Function.Injective g.mulVec := by
    refine (F.inj g).2 fun x y e => ?_
    by_contra ne
    have := (hQ _ (sub_ne_zero.2 ne)).trans_le (h (x - y))
    rw [Matrix.mulVec_sub, e, sub_self, map_zero] at this
    linarith
  refine Ht_le_of F hQ fun u hu h2 => ?_
  have := matrixHeight_le_matrixHeight_add dg F T hu hg (fun x => (h2 x).trans (h x)) hS
  rw [← two_mul] at this
  linarith [mu_two_mul (card ι)]
theorem Ht_mono (F : FormLaws) (T : TauLaws dg) {S : A.M.Sub ι} {Q Q' : Form ι} {h : ℝ} (hS : A.Word S)
    (hQ : Q.PosDef) (hQ' : Q'.PosDef) (le : ∀ x, Q x ≤ Real.exp (2 * h) * Q' x) :
    HeightForForm dg S Q ≤ HeightForForm dg S Q' + h * lg S := by
  refine Ht_le_of F hQ fun g hg h2 => le_of_forall_pos_le_add fun δ hδ => ?_
  have l0 := length_subobject_nonneg S
  have hε : 0 < δ / (lg S + 1) := by positivity
  have hε' : lg S * (δ / (lg S + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  generalize δ / (lg S + 1) = ε at hε hε'
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (Real.exp_lt_exp.2 (show -h - ε < -h by linarith))
  have q0 : (0 : ℝ) < q := (Real.exp_pos _).trans q1
  have q0' : q ≠ 0 := by exact_mod_cast q0.ne'
  have hi : Function.Injective (q • g).mulVec := fun x y e =>
    hg (smul_right_injective _ q0' (by simpa only [Matrix.smul_mulVec] using e))
  have e1 : (q : ℝ) * q * Real.exp (2 * h) ≤ 1 := by
    have a : (q : ℝ) * Real.exp h ≤ 1 := by
      have := mul_le_mul_of_nonneg_right q2.le (Real.exp_pos h).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have b : 0 ≤ (q : ℝ) * Real.exp h := by positivity
    rw [two_mul, Real.exp_add]; nlinarith
  have := matrixHeight_le_height F T hS hQ' hi fun x => by
    have e : re (q • g) = (q : ℝ) • re g := by ext; simp [re]
    rw [e, Matrix.smul_mulVec, QuadraticMap.map_smul, smul_eq_mul]
    have a := mul_le_mul_of_nonneg_left ((h2 x).trans (le x)) (mul_pos q0 q0).le
    have b := mul_le_mul_of_nonneg_right e1 (hQ'.nonneg x)
    linarith
  rw [hv, T.smul q g S hS q0', PP.Sub.map_smul_of_isUnit q0'.isUnit, eq_of_map_eq_of_injective_coeff F hg, abs_of_pos q0] at this
  have l : -h - ε ≤ Real.log q := (Real.le_log_iff_exp_le q0).2 q1.le
  have := mul_le_mul_of_nonneg_left l l0
  rw [hv]
  linarith
omit [Fintype κ] in
theorem posDef_pull {u : Matrix κ ι ℝ} (hu : Function.Injective u.mulVec) {Q : Form κ} (hQ : Q.PosDef) :
    (pull u Q).PosDef := fun x hx => hQ _ fun e => hx (hu (by simpa using e))
theorem hv_one [DecidableEq ι] (T : TauLaws dg) {S : A.M.Sub ι} (hS : A.Word S) : hv dg (1 : Matrix ι ι ℚ) S = -dg.deg S := by
  have := T.split (1 : Matrix ι ι ℤ) 1 S hS (Matrix.mul_one _)
  rw [show intCastMatrix₂ ℚ (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ (by simp) (by simp)] at this
  rw [hv, this, PP.Sub.map_one, zero_sub]

theorem htLaws₀ (dg : Degree A) (F : FormLaws) (T : TauLaws dg) : ∃ C, HtLaws₀ dg C := by
  classical
  refine ⟨16, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι κ _ _ u S Q hS hQ hu h
    obtain ⟨g0, h0, h1⟩ := F.approx Q hQ
    have a := matrixHeight_le_matrixHeight_add dg F T hu h0 (fun x => (h x).trans (h1 x).2) hS
    have b := matrixHeight_le_height F T hS hQ h0 fun x => (h1 x).1
    rw [hv.eq_1 dg u] at a
    linarith [mu_nonneg (card ι + card κ)]
  · intro ι _ g S Q hS hQ h
    have := height_le_matrixHeight_add F T hS hQ h
    rw [hv] at this
    linarith [mu_nonneg (card ι)]
  · intro ι _ S Q Q' h hS hQ hQ' le
    exact Ht_mono F T hS hQ hQ' le
  · intro ι _ S Q h hS hQ
    have hQ' : (Real.exp (2 * h) • Q).PosDef := hQ.smul (Real.exp_pos _)
    refine le_antisymm (Ht_mono F T hS hQ' hQ fun x => by simp) ?_
    have := Ht_mono F T (h := -h) hS hQ hQ' fun x => by
      simp [← mul_assoc, ← Real.exp_add]
    linarith
  · intro ι _ u S Q hS hQ hu
    have hP := posDef_pull ((F.inj u).1 hu) hQ
    obtain ⟨u', h1, h2, h3⟩ := exists_inv hu
    refine le_antisymm (Ht_le_of F hP fun g hg h => ?_) (le_sub_iff_add_le.1 (Ht_le_of F hQ fun g hg h => ?_))
    · have e := matrixHeight_mul dg F T (inj_mul hg h3) u hS
      rw [Matrix.mul_assoc, h1, Matrix.mul_one] at e
      have := matrixHeight_le_height F T (Arith.word_map u hS) hQ (inj_mul hg h3) fun x => by
        have := h (re u' *ᵥ x)
        rwa [pull_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← re_mul, ← re_mul, h2, re_one,
          Matrix.one_mulVec] at this
      linarith
    · have e := matrixHeight_mul dg F T hg u hS
      have := matrixHeight_le_height F T hS hP (inj_mul hg hu) fun x => by
        rw [re_mul, ← Matrix.mulVec_mulVec]; exact h _
      linarith
  · intro ι κ _ _ S S' Q Q' hS hS' hQ hQ'
    obtain ⟨g, h0, h1⟩ := F.approx Q hQ
    obtain ⟨g', h0', h1'⟩ := F.approx Q' hQ'
    have hW := Arith.word_osum_of_word hS hS'
    have hP := posDef_orthogonalSumForm hQ hQ'
    have e : ∀ x, euc (ι ⊕ κ) (re (fromBlocks g 0 0 g') *ᵥ x) =
        euc ι (re g *ᵥ fun i => x (.inl i)) + euc κ (re g' *ᵥ fun i => x (.inr i)) := by
      intro x
      rw [euclideanForm_sum_type]
      congr 2 <;> funext i <;> simp [re, Matrix.mulVec, dotProduct]
    have hi : Function.Injective (fromBlocks g 0 0 g').mulVec := by
      intro x y e
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at e
      have a := h0 (funext fun i => congrFun e (.inl i))
      have b := h0' (funext fun i => congrFun e (.inr i))
      funext i
      rcases i with i | i
      exacts [congrFun a i, congrFun b i]
    have ev : hv dg (fromBlocks g 0 0 g') (Arith.subDirectSum S S') = hv dg g S + hv dg g' S' := by
      have := dg.oplus _ _ (Arith.word_map g hS) (Arith.word_map g' hS')
      rw [hv, hv, hv, T.osum g g' S S' hS hS', PP.Sub.map_fromBlocks, this]
      ring
    have a1 := matrixHeight_le_height F T hW hP hi fun x => by
      rw [e, orthogonalSumForm_apply]; exact add_le_add (h1 _).1 (h1' _).1
    have a2 := height_le_matrixHeight_add F T hW hP (g := fromBlocks g 0 0 g') fun x => by
      rw [e, orthogonalSumForm_apply, mul_add]; exact add_le_add (h1 _).2 (h1' _).2
    have b1 := matrixHeight_le_height F T hS hQ h0 fun x => (h1 x).1
    have b2 := height_le_matrixHeight_add F T hS hQ fun x => (h1 x).2
    have c1 := matrixHeight_le_height F T hS' hQ' h0' fun x => (h1' x).1
    have c2 := height_le_matrixHeight_add F T hS' hQ' fun x => (h1' x).2
    rw [Fintype.card_sum] at a2
    have m1 := mu_mono (Nat.le_add_right (card ι) (card κ))
    have m2 := mu_mono (Nat.le_add_left (card κ) (card ι))
    have m3 := mu_nonneg (card ι + card κ)
    simp only [Arith.subDirectSum] at a1 a2 ev
    rw [abs_le]
    constructor <;> linarith
  · intro ι _ Q hQ
    have z : ∀ g : Matrix ι ι ℚ, hv dg g (⊥ : A.M.Sub ι) = 0 := fun g => by
      rw [hv, T.zero g ⊥ Arith.word_bot (PP.Sub.map_bot g), PP.Sub.map_bot, T.deg_bot, sub_zero]
    obtain ⟨g, h0, h1⟩ := F.approx Q hQ
    exact le_antisymm (Ht_le_of F hQ fun g _ _ => (z g).le)
      ((z g).ge.trans (matrixHeight_le_height F T Arith.word_bot hQ h0 fun x => (h1 x).1))
  · intro ι _ S hS
    have a := matrixHeight_le_height F T hS euclideanForm_posDef (g := 1) (fun x y e => by simpa using e) fun x => by simp
    have b := height_le_matrixHeight_add F T hS euclideanForm_posDef (g := 1) fun x => by
      rw [re_one, Matrix.one_mulVec]; linarith [euclideanForm_nonneg x]
    rw [hv_one T hS] at a b
    exact ⟨a, by linarith [mu_nonneg (card ι)]⟩
  · intro ι _ g S Q hS
    have : ∀ u : Matrix ι ι ℚ, dg.deg (((A.act.hom g).app ι S).map u : A.M.Sub ι) = dg.deg (S.map u : A.M.Sub ι) :=
      fun u => by rw [← (A.act.hom g).app_map, dg.act g _ (Arith.word_map u hS)]
    simp only [HeightForForm, T.act, this]

end HeightLimitLattices
