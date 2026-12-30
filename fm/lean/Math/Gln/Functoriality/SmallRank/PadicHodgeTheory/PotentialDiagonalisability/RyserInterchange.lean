import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TriangularMinors
section

open scoped Classical
open Finset

namespace PadicHodge.TriangularMinors
variable {n N : ℕ}
theorem discrete_intermediate_value₂ (F G : ℕ → ℕ) (k N : ℕ) (hk : k < N) (h1 : G (k + 1) ≤ F (k + 1)) (h2 : F N ≤ G N)
    (hF : ∀ j, F j ≤ F (j + 1)) (hG : ∀ j, G (j + 1) ≤ G j + 1) : ∃ r, k < r ∧ r ≤ N ∧ F r = G r := by
  by_contra c
  push Not at c
  have : ∀ j, k + 1 + j ≤ N → G (k + 1 + j) < F (k + 1 + j) := fun j => by
    induction j with
    | zero => intro h; have := c (k + 1) (by omega) h; simp; omega
    | succ j ih =>
      intro h
      have := ih (by omega); have := c (k + 1 + j + 1) (by omega) h
      have := hF (k + 1 + j); have := hG (k + 1 + j)
      rw [← add_assoc]; omega
  have := this (N - (k + 1)) (by omega)
  rw [show k + 1 + (N - (k + 1)) = N by omega] at this
  omega
noncomputable def cn {α : Type} [Fintype α] (B : α → Prop) : ℕ := (univ.filter B).card
theorem cn_congr_of_iff {α : Type} [Fintype α] {B B' : α → Prop} (h : ∀ t, B t ↔ B' t) : cn B = cn B' := by
  rw [show B = B' from funext fun t => propext (h t)]
theorem card_filter_eq_predCard {α : Type} [Fintype α] (B : α → Prop) [DecidablePred B] : (univ.filter B).card = cn B := by
  unfold cn; congr
theorem predCard_mono {α : Type} [Fintype α] {B B' : α → Prop} (h : ∀ t, B t → B' t) : cn B ≤ cn B' :=
  card_le_card fun t => by simpa using h t
theorem predCard_lt_of_strict {α : Type} [Fintype α] {B B' : α → Prop} (h : ∀ t, B t → B' t) (t) (h1 : B' t)
    (h2 : ¬ B t) : cn B < cn B' :=
  card_lt_card ⟨fun t => by simpa using h t, fun c => h2 (by simpa using c (x := t) (by simpa using h1))⟩
theorem spl {α : Type} [Fintype α] (I B : α → Prop) :
    cn B = cn (fun t => I t ∧ B t) + cn fun t => ¬ I t ∧ B t := by
  rw [cn, ← card_filter_add_card_filter_not I, filter_filter, filter_filter, card_filter_eq_predCard, card_filter_eq_predCard]
  simp only [and_comm]
theorem predCard_val_eq_le_one (B : Fin N → Prop) (j : ℕ) : cn (fun t => t.val = j ∧ B t) ≤ 1 :=
  card_le_one.2 fun a ha b hb => by
    simp only [mem_filter] at ha hb; exact Fin.ext (ha.2.1.trans hb.2.1.symm)
theorem predCard_comp_perm (w : Equiv.Perm (Fin n)) (B : Fin n → Prop) : cn (fun l => B (w l)) = cn B :=
  card_bij (fun l _ => w l) (by simp) (by simp) fun b hb => ⟨w⁻¹ b, by simpa using hb, by simp⟩
def sw (x : Fin N → Equiv.Perm (Fin n)) (k r : ℕ) (i i' : Fin n) (t : Fin N) : Equiv.Perm (Fin n) :=
  (if k ≤ t.val ∧ t.val < r then Equiv.swap i i' else 1) * x t
variable (act : Fin N → Prop) (a : Fin N → ℕ)
noncomputable def cI (x : Fin N → Equiv.Perm (Fin n)) (k r : ℕ) (l : Fin n) : ℕ :=
  cn fun t : Fin N => (k ≤ t.val ∧ t.val < r) ∧ act t ∧ ((x t)⁻¹ l).val < a t
noncomputable def cT (x : Fin N → Equiv.Perm (Fin n)) (l : Fin n) : ℕ :=
  cn fun t : Fin N => act t ∧ ((x t)⁻¹ l).val < a t
theorem intervalCount_swap (x : Fin N → Equiv.Perm (Fin n)) (k r i i' l) :
    cI act a (sw x k r i i') k r l = cI act a x k r (Equiv.swap i i' l) :=
  cn_congr_of_iff fun t => and_congr_right fun h => by simp [sw, h]
theorem cT_sw_eq_of_cI_eq (x : Fin N → Equiv.Perm (Fin n)) (k r i i') (h : cI act a x k r i = cI act a x k r i') (l) :
    cT act a (sw x k r i i') l = cT act a x l := by
  rw [cT, cT, spl fun t : Fin N => k ≤ t.val ∧ t.val < r, spl (fun t : Fin N => k ≤ t.val ∧ t.val < r)
    fun t => act t ∧ ((x t)⁻¹ l).val < a t]
  congr 1
  · refine (intervalCount_swap act a x k r i i' l).trans (?_ : _ = cI act a x k r l)
    rw [Equiv.swap_apply_def]; split_ifs with c c' <;> simp [*]
  · exact cn_congr_of_iff fun t => and_congr_right fun h => by simp [sw, h]
theorem ex_r (x : Fin N → Equiv.Perm (Fin n)) (k : Fin N) (i i') (h1 : ¬ ((x k)⁻¹ i').val < a k)
    (h2 : cI act a x k N i ≤ cI act a x k N i') :
    ∃ r, k.val < r ∧ r ≤ N ∧ cI act a x k r i = cI act a x k r i' := by
  refine discrete_intermediate_value₂ _ _ k N k.2 (predCard_mono fun t ht => ?_) h2 (fun j => predCard_mono fun t ht => ⟨by omega, ht.2⟩)
    fun j => ?_
  · obtain rfl : t = k := Fin.ext (by omega)
    exact absurd ht.2.2 h1
  · rw [cI, spl fun t : Fin N => t.val = j, add_comm]
    exact add_le_add (predCard_mono fun t ht => ⟨by omega, ht.2.2⟩) (predCard_val_eq_le_one _ _)
theorem ryser_interchange (R : (Fin N → Equiv.Perm (Fin n)) → (Fin N → Equiv.Perm (Fin n)) → Prop)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (eq : ∀ x y, (∀ t l, ((x t)⁻¹ l).val < a t ↔ ((y t)⁻¹ l).val < a t) → R x y)
    (mv : ∀ x k r i i', k ≤ r → r ≤ N → i ≠ i' → cI act a x k r i = cI act a x k r i' →
      R x (sw x k r i i')) (x y) (h : ∀ l, cT act a x l = cT act a y l) : R x y := by
  have mv' : ∀ x k r i i', k ≤ r → r ≤ N → i ≠ i' → cI act a x k r i = cI act a x k r i' →
      R (sw x k r i i') x := fun x k r i i' a1 a2 a3 a4 => by
    have := mv (sw x k r i i') k r i i' a1 a2 a3 (by simp [intervalCount_swap, a4])
    convert this using 1
    funext t; simp only [sw]; split_ifs <;> simp
  suffices ∀ j k, k + j = N → ∀ x y, (∀ t : Fin N, t.val < k → ∀ l, ((x t)⁻¹ l).val < a t ↔
      ((y t)⁻¹ l).val < a t) → (∀ l, cT act a x l = cT act a y l) → R x y from
    this N 0 (by simp) x y (by simp) h
  intro j
  induction j with
  | zero => intro k hk x y h1 _; exact eq x y fun t => h1 t (by omega)
  | succ j ih =>
    intro k hk
    let κ : Fin N := ⟨k, by omega⟩
    suffices ∀ m (x y : Fin N → Equiv.Perm (Fin n)),
        cn (fun l => ((x κ)⁻¹ l).val < a κ ∧ ¬ ((y κ)⁻¹ l).val < a κ) = m →
        (∀ t : Fin N, t.val < k → ∀ l, ((x t)⁻¹ l).val < a t ↔ ((y t)⁻¹ l).val < a t) →
        (∀ l, cT act a x l = cT act a y l) → R x y from
      fun x y => this _ x y rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro x y hm h1 h2
    have c0 : cn (fun l => ((x κ)⁻¹ l).val < a κ) = cn fun l => ((y κ)⁻¹ l).val < a κ :=
      (predCard_comp_perm _ fun l => l.val < a κ).trans (predCard_comp_perm _ fun l => l.val < a κ).symm
    by_cases e : ∀ l, ((x κ)⁻¹ l).val < a κ ↔ ((y κ)⁻¹ l).val < a κ
    · refine ih (k + 1) (by omega) x y (fun t ht => ?_) h2
      by_cases c : t = κ
      · exact c ▸ e
      · exact h1 t (by have : t.val ≠ k := fun c' => c (Fin.ext c'); omega)
    obtain ⟨i, hi, hi2⟩ : ∃ i, ((x κ)⁻¹ i).val < a κ ∧ ¬ ((y κ)⁻¹ i).val < a κ := by
      by_contra c
      push Not at c
      refine e fun l => ⟨c l, fun b => by_contra fun b' => (predCard_lt_of_strict c l b b').ne c0⟩
    obtain ⟨i', hi', hi2'⟩ : ∃ i, ((y κ)⁻¹ i).val < a κ ∧ ¬ ((x κ)⁻¹ i).val < a κ := by
      by_contra c
      push Not at c
      exact (predCard_lt_of_strict c i hi hi2).ne' c0
    have ne : i ≠ i' := fun c => hi2 (c ▸ hi')
    have tl : ∀ l, cI act a x k N l = cI act a y k N l := fun l => by
      have := h2 l
      rw [cT, cT, spl fun t : Fin N => k ≤ t.val ∧ t.val < N, spl (fun t : Fin N => k ≤ t.val ∧ t.val < N)
        fun t => act t ∧ ((y t)⁻¹ l).val < a t, cn_congr_of_iff (B := fun t : Fin N => ¬ _ ∧ _) fun t =>
          and_congr_right fun c => and_congr_right fun _ => h1 t (by omega) l] at this
      exact add_right_cancel this
    rcases le_total (cI act a x k N i) (cI act a x k N i') with c | c
    · obtain ⟨r, r1, r2, r3⟩ := ex_r act a x κ i i' hi2' c
      have r1' : k < r := r1
      refine tr _ _ _ (mv x k r i i' r1.le r2 ne r3) (ihm _ ?_ _ _ rfl (fun t ht l => ?_) fun l => ?_)
      · refine hm ▸ predCard_lt_of_strict (fun l => ?_) i ⟨hi, hi2⟩ (by simp [sw, κ, r1']; intro b; exact absurd b hi2')
        simp only [sw, κ, le_refl, r1', and_self, if_true, mul_inv_rev, Equiv.swap_inv,
          Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        split_ifs with b b'
        · exact fun z => absurd z.1 hi2'
        · exact fun z => absurd (b' ▸ hi') z.2
        · exact id
      · simpa [sw, ht.not_ge] using h1 t ht l
      · rw [cT_sw_eq_of_cI_eq act a x k r i i' r3, h2]
    · obtain ⟨r, r1, r2, r3⟩ := ex_r act a y κ i' i hi2 (by rwa [← tl, ← tl])
      have r1' : k < r := r1
      refine tr _ _ _ (ihm _ ?_ _ _ rfl (fun t ht l => ?_) fun l => ?_) (mv' y k r i' i r1.le r2 ne.symm r3)
      · refine hm ▸ predCard_lt_of_strict (fun l => ?_) i ⟨hi, hi2⟩ (by simp [sw, κ, r1']; intro _; exact hi')
        simp only [sw, κ, le_refl, r1', and_self, if_true, mul_inv_rev, Equiv.swap_inv,
          Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        split_ifs with b b'
        · exact fun z => absurd (b ▸ z.1) hi2'
        · exact fun z => absurd hi' z.2
        · exact id
      · simpa [sw, ht.not_ge] using h1 t ht l
      · rw [cT_sw_eq_of_cI_eq act a y k r i' i r3, h2]
end PadicHodge.TriangularMinors
end
section

open scoped Matrix Classical
open Polynomial

namespace PadicHodge.TriangularMinors
noncomputable section
variable {T T' : Type} [CommRing T] [CommRing T'] {n N : ℕ}
def trU {i j : Fin n} (h : i ≠ j) (c : T) : GL (Fin n) T :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by simp [Matrix.transvection_mul_transvection_same _ _ h],
    by simp [Matrix.transvection_mul_transvection_same _ _ h]⟩
def transvectionProduct {i j : Fin n} (h : i ≠ j) (c c' : T) : GL (Fin n) T := trU h c * trU h.symm c' * trU h c
theorem tr_map (f : T →+* T') (i j : Fin n) (c : T) :
    (Matrix.transvection i j c).map f = Matrix.transvection i j (f c) := by
  ext a b
  simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, apply_ite f]
theorem generalLinearGroup_map_bet (f : T →+* T') {i j : Fin n} (h : i ≠ j) (c c' : T) :
    Matrix.GeneralLinearGroup.map f (transvectionProduct h c c') = transvectionProduct h (f c) (f c') := Units.ext (by
  change (transvectionProduct h c c').val.map f = _
  simp only [transvectionProduct, trU, Units.val_mul, Matrix.map_mul, tr_map])
theorem transvectionProduct_zero_zero {i j : Fin n} (h : i ≠ j) : transvectionProduct h (0 : T) 0 = 1 := Units.ext (by simp [transvectionProduct, trU])
theorem tr_diag (i j : Fin n) (c c' : T) (M : Fin n → T) (e : c * M j = M i * c') :
    Matrix.transvection i j c * Matrix.diagonal M = Matrix.diagonal M * Matrix.transvection i j c' := by
  simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with h
  · rw [← h.1, ← h.2, e]
  · simp
theorem bet_mul_diagonal_eq_diagonal_mul_bet {i j : Fin n} (h : i ≠ j) (c c' d d' : T) (M : Fin n → T) (e : c * M j = M i * d)
    (e' : c' * M i = M j * d') :
    (transvectionProduct h c c').val * Matrix.diagonal M = Matrix.diagonal M * (transvectionProduct h d d').val := by
  simp only [transvectionProduct, trU, Units.val_mul, Matrix.mul_assoc]
  rw [tr_diag _ _ _ _ _ e, ← Matrix.mul_assoc (Matrix.transvection j i c'), tr_diag _ _ _ _ _ e',
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, tr_diag _ _ _ _ _ e]
  simp only [Matrix.mul_assoc]
def Mono (σ : Equiv.Perm (Fin n)) (x : GL (Fin n) T) : Prop := ∃ v, x = dgU v * pmU T σ
theorem Mono.mul {σ σ' : Equiv.Perm (Fin n)} {x y : GL (Fin n) T} (h : Mono σ x) (h' : Mono σ' y) :
    Mono (σ * σ') (x * y) := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨v', rfl⟩ := h'
  exact ⟨_, by rw [mul_assoc, ← mul_assoc (pmU T σ), permUnit_mul_diagonalUnit, mul_assoc, ← permUnit_mul₂, ← mul_assoc, ← diagonalUnit_mul]⟩
theorem monomial_permUnit (σ : Equiv.Perm (Fin n)) : Mono σ (pmU T σ) := ⟨1, by simp [diagonalUnit_one]⟩
theorem monomial_diagonalUnit (v : Fin n → Tˣ) : Mono 1 (dgU v) := ⟨v, by simp [permUnit_one]⟩
theorem mono_one : Mono (1 : Equiv.Perm (Fin n)) (1 : GL (Fin n) T) := diagonalUnit_one (T := T) ▸ monomial_diagonalUnit 1
theorem Mono.inv {σ : Equiv.Perm (Fin n)} {x : GL (Fin n) T} (h : Mono σ x) : Mono σ⁻¹ x⁻¹ := by
  obtain ⟨v, rfl⟩ := h
  simpa [permUnit_inv₂, diagonalUnit_inv] using (monomial_permUnit (T := T) σ⁻¹).mul (monomial_diagonalUnit v⁻¹)
theorem mono_swap_bet {i j : Fin n} (h : i ≠ j) (e : Tˣ) : Mono (Equiv.swap i j) (transvectionProduct h e.val (-e⁻¹.val)) := by
  refine ⟨fun l => if l = i then e else if l = j then -e⁻¹ else 1, Units.ext ?_⟩
  have : (transvectionProduct h e.val (-e⁻¹.val)).val = 1 - Matrix.single i i 1 - Matrix.single j j 1 +
      Matrix.single i j e.val - Matrix.single j i e⁻¹.val := by
    simp only [transvectionProduct, trU, Units.val_mul, Matrix.transvection, mul_add, add_mul, one_mul, mul_one,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h,
      Matrix.single_mul_single_of_ne _ _ _ _ h.symm, mul_neg, neg_mul, Units.mul_inv, Units.inv_mul,
      ← Matrix.single_neg]
    abel
  rw [this]
  ext a b
  simp only [dgU, pmU, pm, Units.val_mul, Matrix.diagonal_mul, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Equiv.swap_apply_def]
  have h' := h.symm
  clear this
  by_cases a1 : a = i
  · subst a1
    by_cases b1 : b = a
    · simp [b1, h, h']
    · by_cases b2 : b = j <;> simp [h, h', b1, b2, Ne.symm b1, @eq_comm _ j b]
  by_cases a2 : a = j
  · subst a2
    by_cases b1 : b = i
    · simp [b1, h, h']
    · by_cases b2 : b = a <;> simp [h, h', b1, b2, Ne.symm b1, @eq_comm _ a b]
  · have := Ne.symm a1
    have := Ne.symm a2
    by_cases b1 : b = i
    · simp [*]
    · by_cases b2 : b = j <;> simp [*]

theorem tup_diagonal_eq_diagonal_prod_mul (E : Fin N → Fin n → T) (k r : ℕ) (kr : k ≤ r) (rN : r ≤ N) (β β' z : GL (Fin n) T)
    (e : β.val * Matrix.diagonal (∏ t : Fin N with k ≤ t.val ∧ t.val < r, E t) =
      Matrix.diagonal (∏ t : Fin N with k ≤ t.val ∧ t.val < r, E t) * β'.val) :
    tup (fun i => ((if i.val = k then β else 1) * (if i.val = r then β'⁻¹ else 1) *
      if i = Fin.last N then z else 1).val) (fun t => Matrix.diagonal (E t)) =
    Matrix.diagonal (∏ t, E t) * z.val := by
  let P : ℕ → ℕ → Matrix (Fin n) (Fin n) T := fun a b =>
    Matrix.diagonal (∏ t : Fin N with a ≤ t.val ∧ t.val < b, E t)
  have P0 : ∀ a, P a a = 1 := fun a => by
    simp only [P]; rw [Finset.filter_false_of_mem (by intros; omega)]; simp
  have P1 : ∀ a (t : Fin N), a ≤ t.val → P a (t.val + 1) = P a t * Matrix.diagonal (E t) := fun a t h => by
    simp only [P, Matrix.diagonal_mul_diagonal]
    rw [show (Finset.univ.filter fun s : Fin N => a ≤ s.val ∧ s.val < t.val + 1) =
      insert t (Finset.univ.filter fun s : Fin N => a ≤ s.val ∧ s.val < t.val) by
        ext s; simp [Fin.ext_iff]; omega, Finset.prod_insert (by simp), mul_comm]
    rfl
  have P2 : P 0 k * P k r = P 0 r := by
    simp only [P, Matrix.diagonal_mul_diagonal]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun s : Fin N => 0 ≤ s.val ∧ s.val < r)
      fun s => s.val < k, Finset.filter_filter, Finset.filter_filter]
    congr 1; ext l; rw [Pi.mul_apply]
    refine congrArg₂ (· * ·) ?_ ?_ <;>
      exact congrFun (Finset.prod_congr (Finset.filter_congr fun s _ => by omega) fun _ _ => rfl) l
  have e' : β.val * P k r * β'⁻¹.val = P k r := by simp only [P]; rw [e, Units.mul_inv_cancel_right]
  have e'' : k = r → β.val * β'⁻¹.val = 1 := fun h => by simpa [← h, P0] using e'
  have := apply_last_eq_mul_tup_of_succ (fun i => ((if i.val = k then β else 1) * (if i.val = r then β'⁻¹ else 1) *
      if i = Fin.last N then z else 1).val) (fun t => Matrix.diagonal (E t))
    (fun i => (if k ≤ i.val ∧ i.val < r then P 0 k * β.val * P k i else P 0 i) *
      (if i = Fin.last N then z else 1).val) 1 ?_ fun t => ?_
  · rw [one_mul] at this
    rw [← this, if_neg (by simp [rN]), if_pos rfl]
    simp [P]
  · simp only [Units.val_mul, Fin.val_zero, one_mul, P0]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rcases Nat.eq_zero_or_pos r with rfl | h'
      · simpa using (e'' rfl).symm
      · simp [h', h'.ne, P0]
    · simp [h.ne, h.not_ge, show 0 ≠ r by omega]
  · simp only [Units.val_mul, Fin.val_succ, Fin.val_castSucc, Fin.castSucc_ne_last, if_false,
      Units.val_one, mul_one, ← Matrix.mul_assoc]
    congr 1
    by_cases h1 : t.val + 1 = k
    · rw [if_neg (c := k ≤ t.val ∧ _) (by omega), ← P1 _ _ (Nat.zero_le _), if_pos h1]
      by_cases h2 : k = r
      · rw [if_pos (h1.trans h2), if_neg (by omega), Matrix.mul_assoc, e'' h2, mul_one]
      · rw [if_neg (c := t.val + 1 = r) (by omega), if_pos (by omega), h1, P0]; rfl
    rw [if_neg h1, Units.val_one, mul_one]
    by_cases h2 : t.val + 1 = r
    · rw [if_pos h2, if_neg (by omega), if_pos (by omega), Matrix.mul_assoc _ (P k _), ← P1 _ _ (by omega),
        h2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β.val, e', P2]
    rw [if_neg h2, Units.val_one, mul_one]
    by_cases h3 : k ≤ t.val ∧ t.val < r
    · rw [if_pos h3, if_pos (by omega), P1 _ _ h3.1, ← Matrix.mul_assoc]
    · rw [if_neg h3, if_neg (by omega), P1 _ _ (Nat.zero_le _)]

variable {V : Type} [CommRing V] [IsDomain V] (S : SpecialFibreDatum V n N)
theorem exists_eq_permTwist_diagonalUnit {w} {h : S.Tp V} (H : S.IsDiagonalChain w h) :
    ∃ v : S.J → Fin n → Vˣ, h = fun ψ => cj (w ψ) fun i => if i = Fin.last N then dgU (v ψ) else 1 := by
  obtain ⟨v, hv⟩ := H
  have : ∀ ψ l, IsUnit (v ψ l) := fun ψ => by
    have := (h ψ (Fin.last N)).isUnit
    rw [hv, dgT, if_pos rfl, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_diagonal] at this
    exact fun l => IsUnit.prod_univ_iff.1 (isUnit_of_mul_isUnit_right this) l
  choose u hu using this
  refine ⟨u, funext₂ fun ψ i => Units.ext ?_⟩
  rw [hv, permTwist_eq_inv_mul_mul, dgT]
  split_ifs with c
  · simp [c, pm_one, pmU, dgU, hu]
  · simp [pmU]
def DiagonalTypeRel (w w' : S.J → Fin N → Equiv.Perm (Fin n)) : Prop :=
  ∀ h, S.IsDiagonalChain w h → S.Sol h → ∃ h', S.IsDiagonalChain w' h' ∧ S.Sol h' ∧ S.Conn h h'
theorem DiagonalTypeRel.trans {w w' w''} (a : DiagonalTypeRel S w w') (b : DiagonalTypeRel S w' w'') : DiagonalTypeRel S w w'' := fun h h1 h2 => by
  obtain ⟨h', a1, a2, a3⟩ := a h h1 h2
  obtain ⟨h'', b1, b2, b3⟩ := b h' a1 a2
  exact ⟨h'', b1, b2, a3.trans b3⟩
theorem diagonalTypeRel_of_lt_iff {w w' : S.J → Fin N → Equiv.Perm (Fin n)}
    (e : ∀ ψ t l, ((w ψ t)⁻¹ l).val < S.a t ↔ ((w' ψ t)⁻¹ l).val < S.a t) : DiagonalTypeRel S w w' := fun h h1 h2 => by
  obtain ⟨v, rfl⟩ := exists_eq_permTwist_diagonalUnit S h1
  obtain ⟨h', d1, d2⟩ := exists_isDg_eqT_cj_dgU S w' fun ψ i => if i = Fin.last N then v ψ else 1
  have : S.SameLatticeChain (fun ψ => cj (w ψ) fun i => if i = Fin.last N then dgU (v ψ) else 1)
      fun ψ => cj (w' ψ) fun i => dgU (if i = Fin.last N then v ψ else 1) := by
    refine ⟨fun _ => 1, fun ψ t => (pmU V (w ψ t))⁻¹ * pmU V (w' ψ t),
      fun ψ t => (pmU V (w ψ t))⁻¹ * pmU V (w' ψ t), fun ψ t => ?_, fun ψ i => ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, Units.inv_mul_eq_iff_eq_mul, pmU_mul_Dm_eq_Dw_mul_pmU, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, pmU_mul_Dm_eq_Dw_mul_pmU, Units.mul_inv_cancel_right]
      simp only [PermutedDiagonal, e]
    · simp only [cj, apply_ite dgU, diagonalUnit_one]
      have : ∀ a b c d e : GL (Fin n) V, a * (b * c * d) * e = a * b * c * (d * e) := by
        intros; simp only [mul_assoc]
      rw [this]
      refine congrArg₂ (· * ·) (congrArg (· * _) ?_) ?_
      · induction i using Fin.cases <;> simp
      · induction i using Fin.lastCases <;> simp
  exact ⟨h', d1, d2.sol S (this.sol S h2), (Relation.ReflTransGen.single (.inl this)).tail (.inl d2)⟩
end
end PadicHodge.TriangularMinors
end
section

open scoped Matrix Classical
open Polynomial

namespace PadicHodge
open TriangularMinors
variable {n N : ℕ} {V : Type} [CommRing V] [IsDomain V] (S : SpecialFibreDatum V n N)
theorem TriangularMinors.diagonalTypeRel_swap_of_intervalCount_eq {u : V} {act} (hA : S.Act u act) (w : S.J → Fin N → Equiv.Perm (Fin n)) (k r : S.J → ℕ)
    {i i' : Fin n} (ne : i ≠ i') (kr : ∀ ψ, k ψ ≤ r ψ) (rN : ∀ ψ, r ψ ≤ N)
    (bal : ∀ ψ, cI (act ψ) S.a (w ψ) (k ψ) (r ψ) i = cI (act ψ) S.a (w ψ) (k ψ) (r ψ) i') :
    DiagonalTypeRel S w fun ψ => sw (w ψ) (k ψ) (r ψ) i i' := fun h h1 h2 => by
  obtain ⟨v, rfl⟩ := exists_eq_permTwist_diagonalUnit S h1
  let E : S.J → Fin N → Fin n → V := fun ψ t l => if ((w ψ t)⁻¹ l).val < S.a t then S.d ψ t else 1
  let M : S.J → Fin n → V := fun ψ => ∏ t : Fin N with k ψ ≤ t.val ∧ t.val < r ψ, E ψ t
  have hM : ∀ ψ l, Associated (M ψ l) (u ^ cI (act ψ) S.a (w ψ) (k ψ) (r ψ) l) := fun ψ l => by
    simp only [M, Finset.prod_apply, cI, cn]
    rw [← Finset.prod_const, Finset.prod_filter, Finset.prod_filter]
    refine Associated.prod _ _ _ fun t _ => ?_
    by_cases c1 : k ψ ≤ t.val ∧ t.val < r ψ
    · by_cases c2 : ((w ψ t)⁻¹ l).val < S.a t
      · by_cases c3 : act ψ t
        · simpa only [E, c1, c2, c3, and_self, if_true] using (hA.2.2 ψ t).1 c3
        · simpa only [E, c1, c2, c3, and_self, if_true, false_and, and_false, if_false,
            associated_one_iff_isUnit] using (hA.2.2 ψ t).2 c3
      · simp only [E, c1, c2, and_self, if_true, and_false, if_false]; rfl
    · simp only [c1, false_and, if_false]; rfl
  choose e he using fun ψ => (hM ψ i).trans ((bal ψ ▸ hM ψ i').symm)
  let m : ∀ (T : Type) [CommRing T], (V →+* T) → T → S.Tp T := fun T _ f s ψ j =>
    (if j.val = k ψ then transvectionProduct ne s (-s) else 1) *
      (if j.val = r ψ then (transvectionProduct ne (f (e ψ) * s) (-(f (e ψ)⁻¹.val * s)))⁻¹ else 1) *
      if j = Fin.last N then Matrix.GeneralLinearGroup.map f (dgU (v ψ)) else 1
  have mev : ∀ (s : V) ψ j, (m V[X] C X ψ j).val.map (evalRingHom s) = (m V (RingHom.id _) s ψ j).val :=
    fun s ψ j => by
    change (Matrix.GeneralLinearGroup.map (evalRingHom s) (m V[X] C X ψ j)).val = _
    simp only [m, map_mul, apply_ite (Matrix.GeneralLinearGroup.map (evalRingHom s)), map_inv, generalLinearGroup_map_bet,
      map_one]
    congr 3
    · simp
    · simp
    · ext a b; simp [dgU]
  have idm : ∀ x : GL (Fin n) V, Matrix.GeneralLinearGroup.map (RingHom.id V) x = x :=
    fun x => Units.ext (by ext; simp)
  have mt : ∀ (T : Type) [CommRing T] (f : V →+* T) (s : T) ψ,
      tup (fun j => (cj (w ψ) (m T f s ψ) j).val) (fun t => Dm n (f (S.d ψ t)) (S.a t)) =
        (Matrix.diagonal (∏ t, E ψ t) * (dgU (v ψ)).val).map f := fun T _ f s ψ => by
    have pe : ∀ F : Finset (Fin N), (∏ t ∈ F, fun l => f (E ψ t l)) = fun l => f ((∏ t ∈ F, E ψ t) l) :=
      fun F => by ext l; simp [Finset.prod_apply]
    have := tup_diagonal_eq_diagonal_prod_mul (fun t l => f (E ψ t l)) (k ψ) (r ψ) (kr ψ) (rN ψ) (transvectionProduct ne s (-s))
      (transvectionProduct ne (f (e ψ) * s) (-(f (e ψ)⁻¹.val * s))) (Matrix.GeneralLinearGroup.map f (dgU (v ψ))) (by
        rw [pe]
        refine bet_mul_diagonal_eq_diagonal_mul_bet _ _ _ _ _ _ ?_ ?_
        · change s * f (M ψ i') = f (M ψ i) * _
          rw [← he, map_mul]; ring
        · change -s * f (M ψ i) = f (M ψ i') * _
          rw [← he, mul_neg, ← mul_assoc, ← map_mul, Units.mul_inv_cancel_right]; ring)
    rw [tup_cj_Dm_eq_tup_Dw, Matrix.map_mul, Matrix.diagonal_map (map_zero f), ← pe]
    simp only [E, apply_ite f, map_one] at this ⊢
    exact this
  have m0 : (fun ψ => cj (w ψ) fun j => if j = Fin.last N then dgU (v ψ) else 1) =
      fun ψ => cj (w ψ) (m V (RingHom.id _) 0 ψ) := by
    simp [m, transvectionProduct_zero_zero, idm]
  rw [m0] at h2 ⊢
  have F : S.IsFamilyEndpoints (fun ψ => cj (w ψ) (m V (RingHom.id _) 0 ψ)) fun ψ => cj (w ψ) (m V (RingHom.id _) 1 ψ) := by
    obtain ⟨g, hg⟩ := h2
    refine ⟨fun ψ => cj (w ψ) (m V[X] C X ψ), ⟨fun ψ => Matrix.GeneralLinearGroup.map C (g ψ), fun ψ => ?_⟩,
      fun ψ j => ⟨permTwist_map (evalRingHom (0 : V)) _ _ _ _ (mev 0 ψ j),
        permTwist_map (evalRingHom (1 : V)) _ _ _ _ (mev 1 ψ j)⟩⟩
    have := congrArg (·.map (C : _ →+* (FractionRing V)[X])) (hg ψ)
    simp only [Matrix.map_mul] at this
    rw [SpecialFibreDatum.mat, show (tup _ fun t => Dm n (S.d ψ t) (S.a t)) = _ from mt V (RingHom.id _) 0 ψ] at this
    rw [SpecialFibreDatum.familyFrobeniusMatrix, mt]
    generalize Matrix.diagonal (∏ t, E ψ t) * (dgU (v ψ)).val = Z at this ⊢
    convert this using 1
    · ext1 i j; simp
    · congr 1; ext1 i j; simp
  have mo : ∀ ψ j, ∃ x, cj (w ψ) (m V (RingHom.id _) 1 ψ) j =
      cj (sw (w ψ) (k ψ) (r ψ) i i') (fun _ => dgU x) j := fun ψ j => by
    let σ := Equiv.swap i i'
    have c1 : (Fin.cons 1 (sw (w ψ) (k ψ) (r ψ) i i') : Fin (N + 1) → _) j =
        (if k ψ < j.val ∧ j.val ≤ r ψ then σ else 1) * (Fin.cons 1 (w ψ) : Fin (N + 1) → _) j := by
      induction j using Fin.cases <;> simp [sw, σ, Nat.lt_succ_iff, Nat.succ_le_iff]
    have c2 : (Fin.snoc (sw (w ψ) (k ψ) (r ψ) i i') 1 : Fin (N + 1) → _) j =
        (if k ψ ≤ j.val ∧ j.val < r ψ then σ else 1) * (Fin.snoc (w ψ) 1 : Fin (N + 1) → _) j := by
      induction j using Fin.lastCases <;> simp [sw, σ, rN ψ]
    have a1 : Mono (if j.val = k ψ then σ else 1) (if j.val = k ψ then transvectionProduct ne (1 : V) (-1) else 1) := by
      split_ifs
      · simpa using mono_swap_bet (T := V) ne 1
      · exact mono_one
    have a2 : Mono (if j.val = r ψ then σ else 1)
        (if j.val = r ψ then (transvectionProduct ne ((e ψ).val * 1) (-((e ψ)⁻¹.val * 1)))⁻¹ else 1) := by
      split_ifs
      · simpa using (mono_swap_bet ne (e ψ)).inv
      · exact mono_one
    have a3 : Mono 1 (if j = Fin.last N then dgU (v ψ) else 1) := by
      split_ifs
      · exact monomial_diagonalUnit _
      · exact mono_one
    obtain ⟨x, hx⟩ := ((monomial_permUnit (if k ψ < j.val ∧ j.val ≤ r ψ then σ else 1)).mul
      ((a1.mul a2).mul a3)).mul (monomial_permUnit (if k ψ ≤ j.val ∧ j.val < r ψ then σ else 1)).inv
    have : (if k ψ < j.val ∧ j.val ≤ r ψ then σ else 1) * ((if j.val = k ψ then σ else 1) *
        (if j.val = r ψ then σ else 1) * 1) * (if k ψ ≤ j.val ∧ j.val < r ψ then σ else 1)⁻¹ = 1 := by
      have := kr ψ
      split_ifs <;> first | omega | simp [σ]
    rw [this, permUnit_one, mul_one (dgU x)] at hx
    refine ⟨x, ?_⟩
    rw [permTwist_eq_inv_mul_mul, permTwist_eq_inv_mul_mul, c1, c2, ← hx, mul_inv_rev, permUnit_mul₂, permUnit_mul₂, permUnit_inv₂, permUnit_inv₂]
    simp only [m, idm, RingHom.id_apply, mul_assoc, inv_mul_cancel_left]
  choose x hx using mo
  obtain ⟨h', d1, d2⟩ := exists_isDg_eqT_cj_dgU S (fun ψ => sw (w ψ) (k ψ) (r ψ) i i') x
  replace d2 : S.SameLatticeChain (fun ψ => cj (w ψ) (m V (RingHom.id _) 1 ψ)) h' := by
    convert d2 using 1
    exact funext₂ hx
  obtain ⟨Hx, s1, s2⟩ := id F
  exact ⟨h', d1, d2.sol S (sol_of_fam S s1 1 _ (map_one _) fun ψ i => (s2 ψ i).2),
    (Relation.ReflTransGen.single (.inr (.inl F))).tail (.inl d2)⟩

theorem sf2 : T.SpecialFibreChainLemma := by
  intro V _ _ _ n N S _ u act hA w w' h h1 h2 h3
  have one : ∀ (w : S.J → Fin N → Equiv.Perm (Fin n)) ψ x y, (∀ l, cT (act ψ) S.a x l = cT (act ψ) S.a y l) →
      DiagonalTypeRel S (Function.update w ψ x) (Function.update w ψ y) := fun w ψ x y e => by
    refine ryser_interchange (act ψ) S.a (fun x y => DiagonalTypeRel S (Function.update w ψ x) (Function.update w ψ y))
      (fun _ _ _ => DiagonalTypeRel.trans S) (fun x y e' => diagonalTypeRel_of_lt_iff S fun ψ' => ?_) (fun x k r i i' a1 a2 a3 a4 => ?_) x y e
    · by_cases c : ψ' = ψ
      · subst c; simpa using e'
      · simp [c]
    · have := diagonalTypeRel_swap_of_intervalCount_eq S hA (Function.update w ψ x) (fun ψ' => if ψ' = ψ then k else 0)
        (fun ψ' => if ψ' = ψ then r else 0) a3 (fun _ => by split_ifs <;> omega)
        (fun _ => by split_ifs <;> omega) fun ψ' => by
          by_cases c : ψ' = ψ
          · subst c; simpa using a4
          · simp [c, cI, cn]
      convert this using 2 with ψ'
      by_cases c : ψ' = ψ
      · subst c; simp
      · ext1 t; simp [c, sw]
  have : ∀ F : Finset S.J, DiagonalTypeRel S w fun ψ => if ψ ∈ F then w' ψ else w ψ := fun F => by
    induction F using Finset.induction_on with
    | empty => exact diagonalTypeRel_of_lt_iff S (by simp)
    | insert ψ F hF ih =>
      refine ih.trans S ?_
      convert one (fun ψ => if ψ ∈ F then w' ψ else w ψ) ψ (w ψ) (w' ψ) (fun l => ?_) using 2 with ψ' ψ'
      · by_cases c : ψ' = ψ <;> simp [c, hF]
      · by_cases c : ψ' = ψ <;> simp [c]
      · simpa only [card_filter_eq_predCard, cT] using h3 ψ l
  have _ := Fintype.ofFinite S.J
  simpa using this Finset.univ h h1 h2
end PadicHodge
end
section

open scoped Classical
open Finset

namespace PadicHodge
open TriangularMinors
theorem TriangularMinors.cn_add_ite_eq_of_iff_off_point {I : Type} [Fintype I] (B B' : I → Prop) (i : I) (h : ∀ t, t ≠ i → (B t ↔ B' t)) :
    cn B' + (if B i then 1 else 0) = cn B + if B' i then 1 else 0 := by
  have : ∀ B : I → Prop, cn (fun t => t = i ∧ B t) = if B i then 1 else 0 := fun B => by
    unfold cn
    split_ifs with c
    · exact card_eq_one.2 ⟨i, by ext t; simp; rintro rfl; exact c⟩
    · simp; exact c
  rw [spl (· = i) B, spl (· = i) B', this, this,
    cn_congr_of_iff (B := fun t => ¬ t = i ∧ B t) fun t => and_congr_right fun c => h t c]
  omega
theorem TriangularMinors.good {n : ℕ} {I : Type} [Fintype I] (a : I → ℕ) (w : I → Equiv.Perm (Fin n)) :
    ∃ (B : Type) (_ : Fintype B) (W : B → Equiv.Perm (Fin n)), 0 < Fintype.card B ∧ ∀ l,
      Fintype.card B * cn (fun i => ((w i)⁻¹ l).val < a i) = ∑ b, cn fun i => ((W b)⁻¹ l).val < a i := by
  have bd : ∀ w : I → Equiv.Perm (Fin n),
      ∑ l, cn (fun i => ((w i)⁻¹ l).val < a i) ^ 2 ≤ n * Fintype.card I ^ 2 := fun w => by
    simpa using sum_le_card_nsmul univ (fun l => cn (fun i => ((w i)⁻¹ l).val < a i) ^ 2) _
      fun l _ => Nat.pow_le_pow_left (card_le_univ _) 2
  induction hm : n * Fintype.card I ^ 2 - ∑ l, cn (fun i => ((w i)⁻¹ l).val < a i) ^ 2
    using Nat.strong_induction_on generalizing w with
  | _ m ih =>
  set r : Fin n → ℕ := fun l => cn fun i => ((w i)⁻¹ l).val < a i with hr
  by_cases c : ∃ i l l', r l' ≤ r l ∧ ((w i)⁻¹ l').val < a i ∧ ¬ ((w i)⁻¹ l).val < a i
  · obtain ⟨i, l, l', c1, c2, c3⟩ := c
    have ne : l ≠ l' := fun e => c3 (e ▸ c2)
    let w' := Function.update w i (Equiv.swap l l' * w i)
    set r' : Fin n → ℕ := fun l => cn fun i => ((w' i)⁻¹ l).val < a i with hr'
    have k : ∀ x, r' x + (if ((w i)⁻¹ x).val < a i then 1 else 0) =
        r x + if ((w i)⁻¹ (Equiv.swap l l' x)).val < a i then 1 else 0 := fun x => by
      have := cn_add_ite_eq_of_iff_off_point (fun t => ((w t)⁻¹ x).val < a t) (fun t => ((w' t)⁻¹ x).val < a t) i
        fun t ht => by simp [w', ht]
      simp only [w', Function.update_self, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply] at this
      convert this
    have k1 : r' l = r l + 1 := by
      have := k l; rwa [Equiv.swap_apply_left, if_neg c3, if_pos c2] at this
    have k2 : r' l' + 1 = r l' := by
      have := k l'; rwa [Equiv.swap_apply_right, if_neg c3, if_pos c2] at this
    have k3 : ∀ x, x ≠ l → x ≠ l' → r' x = r x := fun x h h' => by
      have := k x; rw [Equiv.swap_apply_of_ne_of_ne h h'] at this; omega
    have lt : ∑ x, r x ^ 2 < ∑ x, r' x ^ 2 := by
      have e : ∀ f : Fin n → ℕ, ∑ x, f x = f l + (f l' + ∑ x ∈ (univ.erase l).erase l', f x) := fun f => by
        rw [add_sum_erase _ _ (by simp [ne.symm]), add_sum_erase _ _ (mem_univ _)]
      rw [e, e fun x => r' x ^ 2, sum_congr rfl (g := fun x => r x ^ 2) (f := fun x => r' x ^ 2)
        fun x hx => by simp only [mem_erase] at hx; rw [k3 x hx.2.1 hx.1], k1, ← k2]
      nlinarith
    obtain ⟨B, _, W, h0, h⟩ := ih _ (by have := bd w'; simp only [hr, hr'] at lt; omega) w' rfl
    obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le c1
    refine ⟨Fin (D + 1) × B ⊕ B, inferInstance, Sum.elim (fun x => W x.2) fun b => Equiv.swap l l' * W b,
      by simp [h0], fun x => ?_⟩
    have h1 := h x
    have h2 := h (Equiv.swap l l' x)
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, mul_inv_rev,
      Equiv.swap_inv, Equiv.Perm.mul_apply, ← h1, ← h2, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
    change _ * r x = _ * (_ * r' x) + _ * r' (Equiv.swap l l' x)
    rw [Equiv.swap_apply_def]
    split_ifs with e e'
    · rw [e, k1, hD, ← k2]; ring
    · rw [e', k1, hD, ← k2]; ring
    · rw [k3 x e e']; ring
  · push Not at c
    let σ := Tuple.sort fun l => OrderDual.toDual (r l)
    have hσ : Monotone ((fun l => OrderDual.toDual (r l)) ∘ σ) := Tuple.monotone_sort _
    refine ⟨Unit, inferInstance, fun _ => σ, by simp, fun l => ?_⟩
    simp only [Fintype.card_unique, one_mul, univ_unique, sum_singleton]
    refine cn_congr_of_iff fun i => ?_
    obtain ⟨l, rfl⟩ := σ.surjective l
    have low : ∀ x y, x ≤ y → ((w i)⁻¹ (σ y)).val < a i → ((w i)⁻¹ (σ x)).val < a i :=
      fun x y e => c i _ _ (hσ e)
    have cd : cn (fun x => ((w i)⁻¹ (σ x)).val < a i) = cn fun x : Fin n => x.val < a i :=
      predCard_comp_perm ((w i)⁻¹ * σ) fun x => x.val < a i
    rw [show σ⁻¹ (σ l) = l by simp]
    refine ⟨fun e => by_contra fun e' => ?_, fun e => by_contra fun e' => ?_⟩
    · exact (predCard_lt_of_strict (fun x hx => low x l (by rw [Fin.le_def]; omega) e) l e e').ne' cd
    · refine (predCard_lt_of_strict (fun x hx => ?_) l e e').ne cd
      have : ¬ l ≤ x := fun z => e' (low _ _ z hx)
      rw [Fin.le_def] at this; omega

theorem sf3 : T.PermutationConvexHull := by
  intro n I _ a w
  obtain ⟨B, _, W, h0, h⟩ := good a w
  refine ⟨_, h0, ?_⟩
  rintro _ ⟨k, rfl⟩
  have e : Fin (Fintype.card B * k) ≃ B × Fin k := Fintype.equivOfCardEq (by simp)
  refine ⟨fun b => W (e b).1, fun l => ?_⟩
  simp only [card_filter_eq_predCard]
  rw [e.sum_comp fun x => cn fun i => ((W x.1)⁻¹ l).val < a i, Fintype.sum_prod_type_right]
  simp only [← h]
  simp; ring
end PadicHodge
end
section

open scoped Matrix Classical
open Polynomial Finset

namespace PadicHodge.TriangularMinors
variable {T : Type} [CommRing T] {n N : ℕ}
def DvdMinors (ι : Type) [Fintype ι] [DecidableEq ι] (x : T) (M : Matrix (Fin n) (Fin n) T) : Prop :=
  ∀ r c : ι → Fin n, x ∣ (M.submatrix r c).det
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : T} {M : Matrix (Fin n) (Fin n) T}
theorem DvdMinors.mul_r (h : DvdMinors ι x M) (H : Matrix (Fin n) (Fin n) T) : DvdMinors ι x (M * H) := fun r c => by
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, cb]
  exact dvd_sum fun f _ => (h r f).mul_left _
theorem DvdMinors.tr (h : DvdMinors ι x M) : DvdMinors ι x Mᵀ := fun r c => by
  rw [← Matrix.det_transpose]; exact h c r
theorem DvdMinors.mul_l (h : DvdMinors ι x M) (H : Matrix (Fin n) (Fin n) T) : DvdMinors ι x (H * M) := by
  simpa using (h.tr.mul_r Hᵀ).tr
theorem DvdMinors.map {T' : Type} [CommRing T'] (h : DvdMinors ι x M) (f : T →+* T') : DvdMinors ι (f x) (M.map f) :=
  fun r c => by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact map_dvd f (h r c)
theorem DvdMinors.dm (c : Fin n) (h : DvdMinors {l // c ≤ l} x M) (d : T) (a : ℕ) :
    DvdMinors {l // c ≤ l} ((∏ l : {l // c ≤ l}, if l.1.val < a then d else 1) * x) (Dm n d a * M) := fun r r' => by
  by_cases hr : Function.Injective r
  swap
  · simp only [Function.Injective, not_forall] at hr
    obtain ⟨i, j, e, ne⟩ := hr
    rw [Matrix.det_zero_of_row_eq ne (by ext; simp [e])]
    exact dvd_zero _
  have : (Dm n d a * M).submatrix r r' =
      Matrix.diagonal (fun l => if (r l).val < a then d else 1) * M.submatrix r r' := by
    ext; simp [Dm]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_dvd_mul ?_ (h r r')
  simp only [prod_ite, prod_const, one_pow, mul_one, card_filter_eq_predCard]
  refine pow_dvd_pow _ ?_
  by_cases e : c.val ≤ a
  · have s1 := spl (fun l : {l // c ≤ l} => l.1.val < a) fun _ => True
    have s2 := spl (fun l : {l // c ≤ l} => (r l).val < a) fun _ => True
    have s3 : cn (fun l : {l // c ≤ l} => ¬ (r l).val < a) ≤ cn fun l : {l // c ≤ l} => ¬ l.1.val < a := by
      refine card_le_card_of_injOn (fun l => if h : c ≤ r l then ⟨r l, h⟩ else l) (fun l hl => ?_)
        fun l hl l' hl' e' => ?_
      · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hl ⊢
        rwa [dif_pos (by rw [Fin.le_def]; omega)]
      · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hl hl' e'
        rw [dif_pos (by rw [Fin.le_def]; omega), dif_pos (by rw [Fin.le_def]; omega)] at e'
        exact hr (congrArg Subtype.val e')
    simp only [and_true] at s1 s2
    omega
  · refine (predCard_mono (B' := fun _ => False) fun l hl => ?_).trans (predCard_mono fun _ => False.elim)
    have := Fin.le_def.1 l.2; omega
theorem dv_prod_tup_Dm (c : Fin n) (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (d : Fin N → T) (a : Fin N → ℕ) :
    DvdMinors {l // c ≤ l} (∏ i, ∏ l : {l // c ≤ l}, if l.1.val < a i then d i else 1)
      (tup h fun i => Dm n (d i) (a i)) := by
  induction N with
  | zero => intro _ _; simp
  | succ N ih =>
    rw [tupleProduct_succ, Fin.prod_univ_succ, Matrix.mul_assoc]
    exact ((ih _ _ _).dm c _ _).mul_l _

theorem smith_loc {R V κ : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] (e : κ → R →+* V)
    (hU : ∀ r, (∀ j, IsUnit (e j r)) → IsUnit r) (y : Fin n → R) (y0 : ∀ l, y l ≠ 0)
    (y1 : ∀ j l, e j (y l) ≠ 0) (M : Matrix (Fin n) (Fin n) R)
    (hA : ∀ c : Fin n, DvdMinors {l // c ≤ l} (∏ l : {l // c ≤ l}, y l.1) M)
    (hB : ∀ j, M.map (e j) = Matrix.diagonal fun l => e j (y l)) :
    ∃ H H' : GL (Fin n) R, H.val * M * H'.val = Matrix.diagonal y := by
  have key : ∀ m, m ≤ n → ∃ H H' : GL (Fin n) R,
      (∀ j, (H.val * M * H'.val).map (e j) = Matrix.diagonal fun l => e j (y l)) ∧
      ∀ a b : Fin n, n - m ≤ a.val ∨ n - m ≤ b.val → (H.val * M * H'.val) a b = Matrix.diagonal y a b := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨1, 1, by simpa using hB, fun a b h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨H, H', h1, h2⟩ := ih (by omega)
      let c : Fin n := ⟨n - (m + 1), by omega⟩
      have hc : c.val = n - (m + 1) := rfl
      have h3 := ((hA c).mul_l H.val).mul_r H'.val
      suffices ∃ L U : GL (Fin n) R, (∀ j, (L.val * (H.val * M * H'.val) * U.val).map (e j) =
          Matrix.diagonal fun l => e j (y l)) ∧ ∀ a b : Fin n, c ≤ a ∨ c ≤ b →
          (L.val * (H.val * M * H'.val) * U.val) a b = Matrix.diagonal y a b by
        obtain ⟨L, U, a1, a2⟩ := this
        exact ⟨L * H, H' * U, by simpa only [Units.val_mul, Matrix.mul_assoc, Fin.le_def] using And.intro a1 a2⟩
      generalize H.val * M * H'.val = A at h1 h2 h3
      replace h2 : ∀ a b, c < a ∨ c < b → A a b = Matrix.diagonal y a b := fun a b h =>
        h2 a b (by simp only [Fin.lt_def] at h; omega)
      have dv : ∀ a b, a ≤ c → b ≤ c → y c ∣ A a b := fun a b ha hb => by
        have := h3 (fun l => if l.1 = c then a else l.1) fun l => if l.1 = c then b else l.1
        rw [show A.submatrix (fun l : {l // c ≤ l} => if l.1 = c then a else l.1)
          (fun l : {l // c ≤ l} => if l.1 = c then b else l.1) =
          Matrix.diagonal fun l : {l // c ≤ l} => if l.1 = c then A a b else y l.1 from ?_, Matrix.det_diagonal,
          ← mul_prod_erase _ _ (mem_univ ⟨c, le_rfl⟩), ← mul_prod_erase _ _ (mem_univ ⟨c, le_rfl⟩),
          if_pos rfl, prod_congr rfl (f := fun l : {l // c ≤ l} => if l.1 = c then A a b else y l.1)
            (g := fun l => y l.1) fun l hl => if_neg fun z => (mem_erase.1 hl).1 (Subtype.ext z)] at this
        · exact (mul_dvd_mul_iff_right (prod_ne_zero_iff.2 fun l _ => y0 _)).1 this
        · ext ⟨l, hl⟩ ⟨l', hl'⟩
          simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Subtype.mk.injEq]
          rcases hl.eq_or_lt with rfl | k <;> rcases hl'.eq_or_lt with rfl | k'
          · simp
          · simp [k'.ne, k'.ne', h2 _ _ (.inr k'), (ha.trans_lt k').ne]
          · simp [k.ne', h2 _ _ (.inl k), (hb.trans_lt k).ne']
          · simp [k.ne', k'.ne', h2 _ _ (.inl k), Matrix.diagonal_apply]
      choose! q hq using dv
      have eq : ∀ j a b, a ≤ c → b ≤ c → a = c ∨ b = c → e j (q a b) = if a = b then 1 else 0 :=
        fun j a b ha hb h => mul_left_cancel₀ (y1 j c) (by
          have := congrFun₂ (h1 j) a b
          rw [Matrix.map_apply, hq a b ha hb, map_mul] at this
          rw [this, Matrix.diagonal_apply]
          split_ifs with z
          · rcases h with rfl | rfl <;> simp [z]
          · simp)
      obtain ⟨p, hp⟩ := hU (q c c) fun j => by simp [eq]
      have ep : ∀ j, e j p⁻¹.val = 1 := fun j => by
        have := congrArg (e j) p.inv_mul
        rwa [map_mul, hp, eq j c c le_rfl le_rfl (.inl rfl), if_pos rfl, mul_one, map_one] at this
      let u : Fin n → R := fun a => if a < c then q a c * p⁻¹.val else 0
      let v : Fin n → R := fun b => if b < c then q c b * p⁻¹.val else if b = c then 1 - p⁻¹.val else 0
      have eu : ∀ j, (1 - Matrix.vecMulVec u (Pi.single c 1)).map (e j) = 1 := fun j => by
        ext a b
        by_cases z : a < c <;>
          simp [u, z, Matrix.vecMulVec_apply, Matrix.one_apply, apply_ite (e j), eq j a c, le_of_lt, ne_of_lt]
      have ev : ∀ j, (1 - Matrix.vecMulVec (Pi.single c 1) v).map (e j) = 1 := fun j => by
        ext a b
        by_cases z : b < c <;>
          simp [v, z, Matrix.vecMulVec_apply, Matrix.one_apply, apply_ite (e j), eq j c b, le_of_lt,
            ne_of_gt, ep]
      have un : ∀ L : Matrix (Fin n) (Fin n) R, (∀ j, L.map (e j) = 1) → IsUnit L := fun L hL => by
        rw [Matrix.isUnit_iff_isUnit_det]
        exact hU _ fun j => by rw [RingHom.map_det, RingHom.mapMatrix_apply, hL]; simp
      obtain ⟨L, hL⟩ := un _ eu
      obtain ⟨U, hU⟩ := un _ ev
      refine ⟨L, U, fun j => by rw [Matrix.map_mul, Matrix.map_mul, hL, hU, eu, ev, h1]; simp,
        fun a b h => ?_⟩
      have f : (L.val * A * U.val) a b = A a b - u a * A c b - (A a c - u a * A c c) * v b := by
        have : ∀ b, (L.val * A) a b = A a b - u a * A c b := fun b => by
          simp [hL, sub_mul, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
        rw [hU, mul_sub, Matrix.sub_apply, mul_one, this, ← this c]
        simp [Matrix.mul_apply (M := L.val * A), Matrix.vecMulVec_apply, Pi.single_apply]
      have pp := p.mul_inv
      rw [hp] at pp
      rw [f]
      rcases lt_trichotomy a c with ha | rfl | ha
      · rcases (h.resolve_left ha.not_ge).eq_or_lt with rfl | hb
        · simp only [u, ha, if_true, hq _ _ ha.le le_rfl, hq _ _ le_rfl le_rfl, Matrix.diagonal_apply_ne _ ha.ne]
          linear_combination (y c * q a c * (v c - 1)) * pp
        · simp [v, hb.not_gt, hb.ne', hb.ne, h2 _ _ (.inr hb)]
      · rcases lt_trichotomy b c with hb | rfl | hb
        · simp only [u, v, hb, lt_irrefl, if_true, if_false, hq _ _ le_rfl hb.le, hq _ _ le_rfl le_rfl,
            Matrix.diagonal_apply_ne _ hb.ne']
          linear_combination (-(y c * q c b)) * pp
        · simp only [u, v, lt_irrefl, if_true, if_false, hq _ _ le_rfl le_rfl, Matrix.diagonal_apply_eq]
          linear_combination (y c) * pp
        · simp [u, v, hb.not_gt, hb.ne', h2 _ _ (.inr hb)]
      · simp [u, ha.not_gt, ha.ne', h2 _ _ (.inl ha)]
  obtain ⟨H, H', -, h⟩ := key n le_rfl
  exact ⟨H, H', Matrix.ext fun a b => h a b (by omega)⟩
end PadicHodge.TriangularMinors
end
section

open scoped Matrix Classical
open Polynomial Finset

namespace PadicHodge
open TriangularMinors
theorem TriangularMinors.smith_pts {V : Type} [CommRing V] [IsDomain V] {n : ℕ} (pt : Bool → V) (y : Fin n → V)
    (y0 : ∀ l, y l ≠ 0) (M A B : Matrix (Fin n) (Fin n) V[X])
    (hM : ∀ c : Fin n, DvdMinors {l // c ≤ l} (∏ l : {l // c ≤ l}, C (y l.1)) M)
    (hA : ∀ j, IsUnit (A.map (evalRingHom (pt j)))) (hB : ∀ j, IsUnit (B.map (evalRingHom (pt j))))
    (h : ∀ j, (A * M * B).map (evalRingHom (pt j)) = Matrix.diagonal y) :
    ∃ F : V[X], (∀ j, IsUnit (F.eval (pt j))) ∧ ∀ (T : Type) [CommRing T] (f : V[X] →+* T),
      IsUnit (f F) → ∃ H H' : GL (Fin n) T, M.map f = H.val * (Matrix.diagonal fun l => f (C (y l))) * H'.val := by
  let S : Submonoid V[X] := ⟨⟨{F | ∀ j, IsUnit (F.eval (pt j))},
    fun a b j => by rw [eval_mul]; exact (a j).mul (b j)⟩, fun j => by simp⟩
  have hS : S ≤ nonZeroDivisors V[X] := fun F hF =>
    mem_nonZeroDivisors_of_ne_zero fun z => by simpa [z] using hF true
  let R := Localization S
  have : IsDomain R := IsLocalization.isDomain_localization hS
  have inj : Function.Injective (algebraMap V[X] R) := IsLocalization.injective R hS
  let e : Bool → R →+* V := fun j => IsLocalization.lift (M := S) (g := evalRingHom (pt j)) fun s => s.2 j
  have he : ∀ j (a : V[X]), e j (algebraMap _ _ a) = a.eval (pt j) := fun j a => IsLocalization.lift_eq _ a
  have hU : ∀ r, (∀ j, IsUnit (e j r)) → IsUnit r := fun r hr => by
    obtain ⟨⟨a, s⟩, k⟩ := IsLocalization.surj S r
    have : a ∈ S := fun j => by rw [← he, ← k, map_mul, he]; exact (hr j).mul (s.2 j)
    exact isUnit_of_mul_isUnit_left (k ▸ IsLocalization.map_units R ⟨a, this⟩)
  have mm : ∀ j (P : Matrix (Fin n) (Fin n) V[X]),
      (P.map (algebraMap _ R)).map (e j) = P.map (evalRingHom (pt j)) := fun j P => by
    ext a b; simp [he]
  have un : ∀ P : Matrix (Fin n) (Fin n) V[X], (∀ j, IsUnit (P.map (evalRingHom (pt j)))) →
      IsUnit (P.map (algebraMap _ R)) := fun P hP => by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact hU _ fun j => by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, mm, ← Matrix.isUnit_iff_isUnit_det]; exact hP j
  obtain ⟨H, H', k⟩ := smith_loc e hU (fun l => algebraMap _ R (C (y l)))
    (fun l => by simpa [map_ne_zero_iff _ inj] using y0 l) (fun j l => by simpa [he] using y0 l)
    ((A * M * B).map (algebraMap _ R))
    (fun c => by simpa only [map_prod] using (((hM c).mul_l A).mul_r B).map (algebraMap _ R))
    fun j => by rw [mm, h]; simp [he]
  obtain ⟨A', hA'⟩ := un A hA
  obtain ⟨B', hB'⟩ := un B hB
  let K : Fin 4 → GL (Fin n) R := ![(H * A')⁻¹, H * A', (B' * H')⁻¹, B' * H']
  obtain ⟨F, hF⟩ := IsLocalization.exist_integer_multiples_of_finite S
    fun x : Fin 4 × Fin n × Fin n => (K x.1).val x.2.1 x.2.2
  choose P hP using hF
  let Q : Fin 4 → Matrix (Fin n) (Fin n) V[X] := fun i => Matrix.of fun a b => P (i, a, b)
  have hQ : ∀ i, (Q i).map (algebraMap _ R) = algebraMap _ R F.1 • (K i).val := fun i => by
    ext a b; simp [Q, hP, Algebra.smul_def]
  have sm : ∀ {T : Type} [CommRing T] (f : V[X] →+* T) (c : V[X]) (Z : Matrix (Fin n) (Fin n) V[X]),
      (c • Z).map f = f c • Z.map f := fun f c Z => by ext; simp
  have q1 : Q 0 * Q 1 = (F.1 * F.1) • 1 := Matrix.map_injective inj (by
    simp only [Matrix.map_mul, hQ, sm]; simp [K, smul_smul, -mul_inv_rev, -Units.val_mul]
    rw [← map_mul, algebraMap_smul])
  have q2 : Q 2 * Q 3 = (F.1 * F.1) • 1 := Matrix.map_injective inj (by
    simp only [Matrix.map_mul, hQ, sm]; simp [K, smul_smul, -mul_inv_rev, -Units.val_mul]
    rw [← map_mul, algebraMap_smul])
  have q3 : Q 0 * (Matrix.diagonal fun l => C (y l)) * Q 2 = (F.1 * F.1) • M :=
    Matrix.map_injective inj (by
      simp only [Matrix.map_mul, hQ, sm, Matrix.diagonal_map (map_zero _), ← k, ← hA', ← hB']
      simp [K, smul_smul, Matrix.mul_assoc]
      rw [← map_mul, algebraMap_smul])
  refine ⟨F, F.2, fun T _ f ⟨φ, hφ⟩ => ?_⟩
  have u : ∀ Z Z' : Matrix (Fin n) (Fin n) V[X], Z * Z' = (F.1 * F.1) • 1 →
      IsUnit (φ⁻¹.val • Z.map f) := fun Z Z' z => by
    refine IsUnit.of_mul_eq_one (φ⁻¹.val • Z'.map f) ?_
    rw [smul_mul_smul_comm, ← Matrix.map_mul, z, sm, map_mul, ← hφ, smul_smul]
    simp [mul_mul_mul_comm]
  obtain ⟨U, hU⟩ := u _ _ q1
  obtain ⟨U', hU'⟩ := u _ _ q2
  refine ⟨U, U', ?_⟩
  have := congrArg (·.map f) q3
  simp only [Matrix.map_mul, sm, Matrix.diagonal_map (map_zero _), map_mul, ← hφ] at this
  rw [hU, hU', smul_mul_assoc, smul_mul_smul_comm, this, smul_smul]
  simp [mul_mul_mul_comm]

theorem smithF : T.SmithF := by
  intro V _ _ _ _ ξ n N d a act h lam s₀ s₁ hξ hd hl hs
  obtain ⟨H0, H0', e0⟩ := hs s₀ (by simp)
  obtain ⟨H1, H1', e1⟩ := hs s₁ (by simp)
  have hM : ∀ c : Fin n, DvdMinors {l // c ≤ l} (∏ l : {l // c ≤ l}, C (ξ ^ lam l.1))
      (tup h fun i => Dm n (C (d i)) (a i)) := fun c r r' => by
    refine Dvd.dvd.trans ?_ (dv_prod_tup_Dm c h (fun i => C (d i)) a r r')
    rw [prod_comm]
    refine prod_dvd_prod_of_dvd _ _ fun l _ => ?_
    rw [hl, ← prod_const, prod_filter, map_prod]
    refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    by_cases c1 : act i ∧ l.1.val < a i
    · rw [if_pos c1, if_pos c1.2]; exact map_dvd C ((hd i).1 c1.1).symm.dvd
    · rw [if_neg c1, map_one]; exact one_dvd _
  generalize (tup h fun i => Dm n (C (d i)) (a i)) = M at *
  have fin : ∀ (pt : Bool → V) (G G' : Bool → GL (Fin n) V) (A B : Matrix (Fin n) (Fin n) V[X]),
      (∀ j, M.map (eval (pt j)) = (G j).val * (Matrix.diagonal fun l => ξ ^ lam l) * (G' j).val) →
      (∀ j, A.map (evalRingHom (pt j)) = (G j)⁻¹.val) → (∀ j, B.map (evalRingHom (pt j)) = (G' j)⁻¹.val) →
      _ := fun pt G G' A B a1 a2 a3 => smith_pts pt (fun l => ξ ^ lam l)
        (fun _ => pow_ne_zero _ hξ.ne_zero) M A B hM (fun j => a2 j ▸ Units.isUnit _)
        (fun j => a3 j ▸ Units.isUnit _) fun j => by
          rw [Matrix.map_mul, Matrix.map_mul, a2, a3, coe_evalRingHom, a1]; simp [Matrix.mul_assoc]
  simp only [map_pow] at fin
  by_cases c : IsUnit (s₁ - s₀)
  · obtain ⟨u, hu⟩ := c
    have ip : ∀ Z Z' : Matrix (Fin n) (Fin n) V, ∃ A : Matrix (Fin n) (Fin n) V[X],
        A.map (evalRingHom s₀) = Z ∧ A.map (evalRingHom s₁) = Z' := fun Z Z' => by
      refine ⟨Matrix.of fun i j => C (Z i j) + C ((Z' i j - Z i j) * u⁻¹.val) * (X - C s₀), ?_, ?_⟩ <;>
        ext i j <;> simp [← hu]
    obtain ⟨A, a0, a1⟩ := ip H0⁻¹.val H1⁻¹.val
    obtain ⟨B, b0, b1⟩ := ip H0'⁻¹.val H1'⁻¹.val
    obtain ⟨F, f1, f2⟩ := fin (fun j => cond j s₁ s₀) (fun j => cond j H1 H0) (fun j => cond j H1' H0') A B
      (by rintro (_ | _) <;> assumption) (by rintro (_ | _) <;> assumption) (by rintro (_ | _) <;> assumption)
    exact ⟨F, f1 false, f1 true, f2⟩
  · obtain ⟨F, f1, f2⟩ := fin (fun _ => s₀) (fun _ => H0) (fun _ => H0') (H0⁻¹.val.map C) (H0'⁻¹.val.map C)
      (fun _ => e0) (fun _ => by ext; simp) fun _ => by ext; simp
    refine ⟨F, f1 true, ?_, f2⟩
    obtain ⟨z, hz⟩ := sub_dvd_eval_sub s₁ s₀ F
    refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := F.eval s₁) (b := -((s₁ - s₀) * z))
      (by rw [← hz]; simpa using f1 true)).resolve_right fun k => c ?_
    exact isUnit_of_mul_isUnit_left ((IsUnit.neg_iff _).1 k)
end PadicHodge
end
