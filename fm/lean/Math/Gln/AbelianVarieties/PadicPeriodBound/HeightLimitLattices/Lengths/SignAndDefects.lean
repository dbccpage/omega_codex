import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.Morphisms

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype Obj Classical
variable {A : Arith} {dg : Degree A} {C : ℝ}

theorem length_le_card_index {ι : Type} [Fintype ι] (S : A.M.Sub ι) : lg S ≤ card ι := by
  have := length_strictMono.monotone (le_top : S ≤ ⊤)
  rwa [length_top_eq, A.mass, mul_one] at this
theorem height_le_height_add_form (H : HtLaws dg C) {ι : Type} [Fintype ι] {S : A.M.Sub ι} {Q q : Form ι} (hS : A.Word S)
    (hQ : Q.PosDef) (hq : ∀ x, 0 ≤ q x) : HeightForForm dg S Q ≤ HeightForForm dg S (Q + q) := by
  simpa using H.mono S Q (Q + q) 0 hS hQ (posDef_add hQ hq) fun x => by simpa using hq x

theorem len_nonneg (_ : FormLaws) (_ : TauLaws dg) (H : HtLaws dg C) (_ : MorLaws A) :
    ∀ {κ} [Fintype κ] {X : Obj A κ} r, X.IsAdmissibleObject → 0 ≤ X.len dg r :=
  fun _ hX => sub_nonneg.2 (height_le_height_add_form H hX.word hX.pos (exp_smul_normSqForm_nonneg _ _))
theorem len_bot (_ : FormLaws) (_ : TauLaws dg) (H : HtLaws dg C) (_ : MorLaws A) :
    ∀ κ [Fintype κ] r, (bot A κ).len dg r = 0 := fun κ _ r => by
  have p : ∀ Q : Form Empty, HeightForForm dg ⊥ Q = 0 := fun Q => H.bot Q fun x hx => (hx (Subsingleton.elim _ _)).elim
  exact (congrArg₂ (· - ·) (p _) (p _)).trans (sub_self 0)
theorem objectLength_rename (_ : FormLaws) (_ : TauLaws dg) (H : HtLaws dg C) (_ : MorLaws A) :
    ∀ {κ} [Fintype κ] {X : Obj A κ} r g, X.IsAdmissibleObject → (X.ren g).len dg r = X.len dg r :=
  fun _ g hX => congrArg₂ (· - ·) (H.act g _ _ hX.word) (H.act g _ _ hX.word)
theorem len_plain (_ : FormLaws) (_ : TauLaws dg) (H : HtLaws dg C) (_ : MorLaws A) :
    ∀ {κ} [Fintype κ] (S : A.M.Sub κ) {r}, 0 ≤ r → A.Word S →
      |(plain S).len dg r - r * lg S| ≤ 100 * C * mu (card κ) := by
  intro κ _ S r r0 hS
  change |HeightForForm dg S (euc κ + Real.exp (2 * r) • normSqForm (1 : Matrix κ κ ℝ)) - HeightForForm dg S (euc κ) - r * lg S| ≤ _
  have p := posDef_add euclideanForm_posDef (exp_smul_normSqForm_nonneg (2 * r) (1 : Matrix κ κ ℝ))
  have a := H.mono S _ _ (r + 1) hS p euclideanForm_posDef fun x => by
    change euc κ x + _ * normSqForm _ x ≤ _
    rw [normSqForm_apply, one_mulVec]
    have e := mul_le_mul_of_nonneg_right (exp_succ r) (euclideanForm_nonneg x)
    have d := mul_le_mul_of_nonneg_right (one_le_exp₂ r0) (euclideanForm_nonneg x)
    linarith [euclideanForm_nonneg x]
  have b := H.mono S _ _ (-r) hS euclideanForm_posDef p fun x => by
    change _ ≤ _ * (euc κ x + _ * normSqForm _ x)
    rw [normSqForm_apply, one_mulVec, mul_add, ← mul_assoc, ← exp_two_add, neg_add_cancel, mul_zero, Real.exp_zero, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg x))
  have c := mul_le_mul_of_nonneg_right H.one_le (mu_nonneg (card κ))
  rw [abs_le]
  constructor <;> linarith [length_le_card_index S, le_mu (card κ), mu_nonneg (card κ)]
theorem len_defect₂ (H : HtLaws dg C) {κ} [Fintype κ] {X Y : Obj A κ} {φ : Matrix Y.ι X.ι ℚ} {r h} (hX : X.IsAdmissibleObject)
    (hY : Y.IsAdmissibleObject) (h0 : 0 ≤ h) (hS : X.S.map φ = Y.S) (n : ∀ x, Near r h X Y φ x) : Y.len dg r ≤ X.len dg r +
      (HeightForForm dg X.S X.Q - HeightForForm dg Y.S Y.Q - HeightForForm dg (kerQ φ X.S) X.Q - tauQ φ X.S) + 2 * C * er h (X.n + Y.n) := by
  have g := H.gate φ X.S _ _ (h + 1) hX.word (posDef_add hX.pos (exp_smul_normSqForm_nonneg (2 * r) X.a))
    (posDef_add hY.pos (exp_smul_normSqForm_nonneg (2 * r) Y.a)) fun x => by
      obtain ⟨a₁, a₂⟩ := n x
      change Y.Q _ + _ * euc κ (Y.a *ᵥ (re φ *ᵥ x)) ≤ _ * (X.Q x + _ * euc κ (X.a *ᵥ x))
      have b := mul_le_mul_of_nonneg_left (sub_le_two euclideanForm_nonneg (X.a *ᵥ x) (X.a *ᵥ x - Y.a *ᵥ (re φ *ᵥ x)))
        (Real.exp_pos (2 * r)).le
      rw [sub_sub_cancel] at b
      have z := mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (X.a *ᵥ x))
      have q := mul_nonneg (Real.exp_pos (2 * h)).le (hX.pos.nonneg x)
      have e := mul_le_mul_of_nonneg_right (exp_succ h) (add_nonneg (hX.pos.nonneg x) z)
      have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) z
      linarith
  rw [hS] at g
  have k := height_le_height_add_form H (S := kerQ φ X.S) (Arith.word_inf hX.word (Arith.word_comap _ Arith.word_bot)) hX.pos
    (exp_smul_normSqForm_nonneg (2 * r) X.a)
  have l : lg Y.S ≤ ((X.n + Y.n : ℕ) : ℝ) := (length_le_card_index Y.S).trans (Nat.cast_le.2 (Nat.le_add_left _ _))
  have l' := mul_le_mul_of_nonneg_left l h0
  have c := mul_le_mul_of_nonneg_right H.one_le (errorTerm_nonneg h0 (X.n + Y.n))
  have c' := mul_le_mul_of_nonneg_left (mu_le_errorTerm h0 (X.n + Y.n)) (zero_le_one.trans H.one_le)
  have m := le_mu (X.n + Y.n)
  have e : er h (X.n + Y.n) = h * ((X.n + Y.n : ℕ) : ℝ) + mu (X.n + Y.n) := rfl
  change _ ≤ _ + C * mu (X.n + Y.n) at g
  unfold len
  linarith
theorem len_defect (_ : FormLaws) (_ : TauLaws dg) (H : HtLaws dg C) (_ : MorLaws A) :
    ∀ {κ} [Fintype κ] {X Y : Obj A κ} {φ : Matrix Y.ι X.ι ℚ} {r h}, X.IsAdmissibleObject → Y.IsAdmissibleObject → 0 ≤ h →
    X.S.map φ = Y.S → (∀ x, Near r h X Y φ x) → Y.len dg r ≤ X.len dg r +
      (HeightForForm dg X.S X.Q - HeightForForm dg Y.S Y.Q - HeightForForm dg (kerQ φ X.S) X.Q - tauQ φ X.S) + 100 * C * er h (X.n + Y.n) := by
  intro κ _ X Y φ r h hX hY h0 hS n
  have := mul_nonneg (zero_le_one.trans H.one_le) (errorTerm_nonneg h0 (X.n + Y.n))
  linarith [len_defect₂ H hX hY h0 hS n]

section Sum
variable {ι : Type} [Fintype ι] (S S' : A.M.Sub ι)
theorem map_fromCols_oplus_eq_sup : (S.oplus S').map (fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)) = S ⊔ S' := by
  refine le_antisymm (map_cols_le (map_one_le le_sup_left) (map_one_le le_sup_right)) (sup_le ?_ ?_)
  · exact fun x hx => ⟨Sum.elim x 0, PP.Sub.mem_oplus.2 ⟨hx, S'.1.zero_mem⟩, by
      rw [act_fromCols, act_one, act_one]; exact add_zero x⟩
  · exact fun x hx => ⟨Sum.elim 0 x, PP.Sub.mem_oplus.2 ⟨S.1.zero_mem, hx⟩, by
      rw [act_fromCols, act_one, act_one]; exact zero_add x⟩
theorem mem_rationalKer_fromCols_oplus {x} : x ∈ (kerQ (fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)) (S.oplus S')).1 ↔
    ((fun i => x (.inl i)) ∈ S.1 ∧ (fun i => x (.inr i)) ∈ S'.1) ∧
      (fun i => x (.inl i)) + (fun i => x (.inr i)) = 0 := by
  refine and_congr PP.Sub.mem_oplus (PP.Sub.mem_comap.trans ?_)
  rw [act_fromCols, act_one, act_one]
  exact Submodule.mem_bot _
theorem act_fromCols_one_zero (x : ι ⊕ ι → A.M.W) :
    act A.M.W (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι ℚ)) x = fun i => x (.inl i) := by
  rw [act_fromCols, act_one, act_zero, add_zero]
theorem map_rationalKer_oplus_eq_inf : (kerQ (fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)) (S.oplus S')).map
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι ℚ)) = S ⊓ S' := by
  refine PP.Sub.ext fun y => ⟨?_, fun hy => ⟨Sum.elim y (-y), (mem_rationalKer_fromCols_oplus S S').2
    ⟨⟨hy.1, S'.1.neg_mem hy.2⟩, add_neg_cancel y⟩, act_fromCols_one_zero _⟩⟩
  rintro ⟨x, hx, rfl⟩
  obtain ⟨⟨a, b⟩, c⟩ := (mem_rationalKer_fromCols_oplus S S').1 hx
  rw [act_fromCols_one_zero]
  refine ⟨a, ?_⟩
  rw [eq_neg_of_add_eq_zero_left c]
  exact S'.1.neg_mem b
theorem rationalKer_rationalKer_oplus_eq_bot : kerQ (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι ℚ))
    (kerQ (fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)) (S.oplus S')) = ⊥ := by
  refine bot_unique fun x hx => ?_
  obtain ⟨-, c⟩ := (mem_rationalKer_fromCols_oplus S S').1 hx.1
  have d : (fun i => x (.inl i)) = 0 := (act_fromCols_one_zero x).symm.trans (PP.Sub.mem_comap.1 hx.2)
  rw [d, zero_add] at c
  funext k
  cases k with
  | inl i => exact congrFun d i
  | inr i => exact congrFun c i
end Sum
theorem rationalIndex_nonneg_of_int (T : TauLaws dg) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {g : Matrix κ ι ℚ}
    (e : g = intCastMatrix₂ ℚ t) {S : A.M.Sub ι} (hS : A.Word S) : 0 ≤ tauQ g S :=
  e ▸ (T.int t S hS).2.trans (T.int t S hS).1.ge

theorem len_low (_ : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (M : MorLaws A) :
    ∀ {κ} [Fintype κ] {X : Obj A κ} {S S' : A.M.Sub X.ι} r, X.IsAdmissibleObject → A.Word S → A.Word S' →
    (X.on (S ⊔ S')).len dg r ≤ ((X.on S).add (X.on S')).len dg r +
      (HeightForForm dg S X.Q + HeightForForm dg S' X.Q - HeightForForm dg (S ⊔ S') X.Q - HeightForForm dg (S ⊓ S') X.Q) + 100 * C * mu X.n := by
  intro κ _ X S S' r hX hS hS'
  have ok : ∀ {S}, A.Word S → (X.on S).IsAdmissibleObject := fun h => ⟨h, hX.pos, hX.le⟩
  have w := Arith.word_osum_of_word hS hS'
  have p := posDef_orthogonalSumForm hX.pos hX.pos
  have d := len_defect₂ H (X := (X.on S).add (X.on S')) (Y := X.on (S ⊔ S'))
    (φ := fromCols (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ)) (r := r) (M.ok_add (ok hS) (ok hS'))
    (ok (Arith.word_sup hS hS')) le_rfl (map_fromCols_oplus_eq_sup S S') fun (x : X.ι ⊕ X.ι → ℝ) => by
      change X.Q (re (fromCols (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ)) *ᵥ x) ≤ _ * (2 * orthogonalSumForm X.Q X.Q x) ∧
        _ * euc κ (fromCols X.a X.a *ᵥ x - X.a *ᵥ (re (fromCols (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ)) *ᵥ x))
          ≤ _ * (2 * orthogonalSumForm X.Q X.Q x)
      rw [re_cols, cols_mulVec, one_eq, one_eq, mulVec_add, sub_self, map_zero, mul_zero, mul_zero, Real.exp_zero,
        one_mul]
      exact ⟨(add_le_two hX.pos.nonneg _ _).trans (by rw [orthogonalSumForm_apply, mul_add]),
        mul_nonneg two_pos.le (p.nonneg x)⟩
  change _ ≤ _ + (HeightForForm dg (S.oplus S' : A.M.Sub (X.ι ⊕ X.ι)) ((2 : ℝ) • orthogonalSumForm X.Q X.Q) - HeightForForm dg (S ⊔ S') X.Q -
    HeightForForm dg (kerQ (fromCols (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ)) (S.oplus S')) ((2 : ℝ) • orthogonalSumForm X.Q X.Q) -
    tauQ (fromCols (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ)) (S.oplus S' : A.M.Sub (X.ι ⊕ X.ι))) +
    2 * C * (0 * _ + mu (card (X.ι ⊕ X.ι) + card X.ι)) at d
  have wk : A.Word (kerQ (fromCols (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ)) (S.oplus S')) :=
    Arith.word_inf w (Arith.word_comap _ Arith.word_bot)
  have g := H.gate (fromCols (1 : Matrix X.ι X.ι ℚ) (0 : Matrix X.ι X.ι ℚ)) _ _ _ 0 wk (p.smul two_pos) hX.pos
    fun x => by
      change _ ≤ _ * (2 * orthogonalSumForm X.Q X.Q x)
      rw [re_cols, one_eq, re_zero, zero_mulVec, add_zero, mul_zero, Real.exp_zero, orthogonalSumForm_apply]
      linarith [hX.pos.nonneg fun i => x (.inl i), hX.pos.nonneg fun i => x (.inr i)]
  rw [map_rationalKer_oplus_eq_inf, rationalKer_rationalKer_oplus_eq_bot, H.bot _ (p.smul two_pos)] at g
  have t₁ := rationalIndex_nonneg_of_int T (fromCols 1 1) (g := fromCols (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ))
    (by ext i (j | j) <;> simp [intCastMatrix₂, one_apply]) w
  have t₂ := rationalIndex_nonneg_of_int T (fromCols 1 0) (g := fromCols (1 : Matrix X.ι X.ι ℚ) (0 : Matrix X.ι X.ι ℚ))
    (by ext i (j | j) <;> simp [intCastMatrix₂, one_apply]) wk
  have o := (abs_le.1 (H.osum S S' _ _ hS hS' hX.pos hX.pos)).2
  have m := H.mono _ _ _ 1 w (p.smul two_pos) p fun x =>
    mul_le_mul_of_nonneg_right (by linarith [seven_le, show Real.exp (2 * 1) = Real.exp 2 by simp]) (p.nonneg x)
  have l := length_le_card_index (S.oplus S' : A.M.Sub (X.ι ⊕ X.ι))
  rw [card_sum] at l d g
  push_cast at l
  have c0 := zero_le_one.trans H.one_le
  have m₂ : mu (card X.ι + card X.ι) ≤ 4 * mu (card X.ι) := two_mul (card X.ι) ▸ mu_two_mul _
  have m₃ : mu (card X.ι + card X.ι + card X.ι) ≤ 16 * mu (card X.ι) := by
    linarith [mu_mono (show card X.ι + card X.ι + card X.ι ≤ 2 * (2 * card X.ι) by omega),
      mu_two_mul (2 * card X.ι), mu_two_mul (card X.ι)]
  have c := mul_le_mul_of_nonneg_right H.one_le (mu_nonneg (card X.ι))
  change _ ≤ _ + 100 * C * mu (card X.ι)
  unfold Arith.subDirectSum at m t₁
  linarith [mul_le_mul_of_nonneg_left m₂ c0, mul_le_mul_of_nonneg_left m₃ c0, le_mu (card X.ι), mu_nonneg (card X.ι)]

end HeightLimitLattices
