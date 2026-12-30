import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
open FreeGroup

variable {α : Type} [DecidableEq α] {A B p q s u w x z z' : FreeGroup α} {t : Prop} {j k : ℕ}

def Apart (A B : FreeGroup α) : Prop := ∀ l, A.toWord.head? = some l → B.toWord.head? ≠ some l

theorem Apart.symm (h : Apart A B) : Apart B A := fun l hB hA => h l hA hB

theorem apart_one : Apart 1 A := by simp [Apart]

theorem Apart.toWord_eq (h : Apart A B) : (A⁻¹ * B).toWord = A⁻¹.toWord ++ B.toWord := by
  rw [toWord_mul]
  refine IsReduced.reduce_eq (List.IsChain.append isReduced_toWord isReduced_toWord ?_)
  simp only [toWord_inv, invRev, List.getLast?_reverse, List.head?_map, Option.mem_def,
    Option.map_eq_some_iff]
  rintro _ ⟨⟨i, e⟩, hA, rfl⟩ ⟨_, e'⟩ hB ⟨⟩
  have := h _ hA
  cases e <;> cases e' <;> simp_all

theorem Apart.norm_eq (h : Apart A B) : (A⁻¹ * B).norm = A.norm + B.norm := by
  simp [FreeGroup.norm, h.toWord_eq, invRev_length]

theorem Apart.or (h : Apart p q) (hz : (z⁻¹ * z').norm ≤ 1) : Apart z p ∨ Apart z' q := by
  by_contra! hn
  have : Apart z z' := by unfold Apart at *; grind
  have h₁ : z.norm ≠ 0 := fun e => hn.1 (FreeGroup.norm_eq_zero.1 e ▸ apart_one)
  have h₂ : z'.norm ≠ 0 := fun e => hn.2 (FreeGroup.norm_eq_zero.1 e ▸ apart_one)
  have := this.norm_eq
  omega

theorem exists_median (p q s : FreeGroup α) : ∃ m p' q' s', p = m * p' ∧ q = m * q' ∧ s = m * s' ∧
    Apart p' q' ∧ Apart q' s' ∧ Apart p' s' := by
  have strip {A : FreeGroup α} {l} (h : A.toWord.head? = some l) : ((mk [l])⁻¹ * A).norm < A.norm := by
    obtain ⟨L, hL⟩ := List.head?_eq_some_iff.1 h
    have : (mk [l])⁻¹ * A = mk L := by
      rw [inv_mul_eq_iff_eq_mul, mul_mk, List.singleton_append, ← hL, mk_toWord]
    exact this ▸ norm_mk_le.trans_lt (by simp [FreeGroup.norm, hL])
  have grow (A : FreeGroup α) (l) : ((mk [l])⁻¹ * A).norm ≤ 1 + A.norm :=
    (FreeGroup.norm_mul_le ..).trans (by rw [norm_inv_eq]; rfl)
  let f (m : FreeGroup α) := (m * p).norm + (m * q).norm + (m * s).norm
  obtain ⟨m, hm⟩ : ∃ m, ∀ m', f m ≤ f m' := ⟨_, fun m' => Function.argmin_le f m'⟩
  refine ⟨m⁻¹, m * p, m * q, m * s, by simp, by simp, by simp, ?_, ?_, ?_⟩ <;> intro l h h' <;>
    have := hm ((mk [l])⁻¹ * m) <;> simp only [f, mul_assoc] at this <;>
    linarith [strip h, strip h', grow (m * p) l, grow (m * q) l, grow (m * s) l]

theorem four_point (p q s : FreeGroup α) : q.norm + (p⁻¹ * s).norm ≤
    max (p.norm + (q⁻¹ * s).norm) (s.norm + (p⁻¹ * q).norm) := by
  obtain ⟨m, p, q, s, rfl, rfl, rfl, hpq, hqs, hps⟩ := exists_median p q s
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, hpq.norm_eq, hqs.norm_eq, hps.norm_eq]
  have := FreeGroup.norm_mul_le m q
  obtain h | h := hps.or (z := m⁻¹) (z' := m⁻¹) (by simp) <;> have h := h.norm_eq <;>
    rw [inv_inv, norm_inv_eq] at h <;> omega

theorem exists_legs (u w : FreeGroup α) :
    ∃ p q s, u = p⁻¹ * q ∧ w = q⁻¹ * s ∧ Apart p q ∧ Apart q s ∧ Apart p s := by
  obtain ⟨m, p, q, s, hp, hq, rfl, h⟩ := exists_median u⁻¹ 1 w
  obtain rfl := eq_inv_of_mul_eq_one_left hq.symm
  exact ⟨p, q, s, by simpa using congr($hp⁻¹), rfl, h⟩

theorem norm_mul_mod_two (u w : FreeGroup α) : (u * w).norm % 2 = (u.norm + w.norm) % 2 := by
  obtain ⟨p, q, s, rfl, rfl, hpq, hqs, hps⟩ := exists_legs u w
  rw [mul_assoc, mul_inv_cancel_left, hpq.norm_eq, hqs.norm_eq, hps.norm_eq]
  omega

variable [Fintype α]

def position : List (α × Bool) → ℕ
  | [] => 0
  | l :: L => position L * Fintype.card (α × Bool) + Fintype.equivFin _ l + 1

omit [DecidableEq α] in
theorem position_cons_lt {L L' : List (α × Bool)} (h : position L < position L') (l l') :
    position (l :: L) < position (l' :: L') := by
  simp only [position]
  nlinarith [(Fintype.equivFin _ l).2, Nat.zero_le (Fintype.equivFin _ l').1]

omit [DecidableEq α] in
theorem position_lt : ∀ {L L' : List (α × Bool)}, L.length < L'.length → position L < position L'
  | [], _ :: _, _ => Nat.succ_pos _
  | _ :: _, _ :: _, h => position_cons_lt (position_lt (by simpa using h)) ..

omit [DecidableEq α] in
theorem position_injective : ∀ {L L' : List (α × Bool)}, position L = position L' → L = L'
  | [], [], _ => rfl
  | l :: L, l' :: L', h => by
    obtain rfl : L = L' := position_injective (le_antisymm
      (not_lt.1 fun e => (position_cons_lt e ..).ne h.symm) (not_lt.1 fun e => (position_cons_lt e ..).ne h))
    simpa [position, Fin.val_inj] using h

def rank (A : FreeGroup α) : ℕ := position A.toWord

theorem rank_lt (h : A.norm < B.norm) : rank A < rank B := position_lt h

theorem rank_ne (h : A⁻¹ * B ≠ 1) : rank A ≠ rank B := fun e =>
  h (inv_mul_eq_one.2 (toWord_injective (position_injective e)))

theorem Apart.rank_lt (h : Apart z B) (hr : rank A < rank B) : rank (z⁻¹ * A) < rank (z⁻¹ * B) := by
  have hs := toWord_mul_sublist z⁻¹ A
  refine lt_of_le_of_lt (b := position (z⁻¹.toWord ++ A.toWord))
    (hs.length_le.lt_or_eq.elim (position_lt · |>.le) fun e => (congrArg _ (hs.eq_of_length e)).le) ?_
  rw [rank, h.toWord_eq]
  exact z⁻¹.toWord.rec hr fun l _ ih => position_cons_lt ih l l

inductive Weight (t : Prop) : FreeGroup α → ℕ → Prop
  | conj (ht : t) (A e : FreeGroup α) (he : e.norm = 1) : Weight t (A⁻¹ * e * A) (rank A)
  | halves (ht : ¬ t) (A B : FreeGroup α) : Weight t (A⁻¹ * B) (2 ^ rank A + 2 ^ rank B)

theorem Weight.inv (h : Weight t x k) : Weight t x⁻¹ k := by
  obtain ⟨ht, A, e, he⟩ | ⟨ht, A, B⟩ := h
  · simpa [mul_assoc] using Weight.conj ht A e⁻¹ (by simpa)
  · simpa [add_comm] using Weight.halves ht B A

theorem Weight.odd (h : Weight t x k) (ht : t) : x.norm % 2 = 1 := by
  obtain ⟨-, A, e, he⟩ | ⟨ht', A, B⟩ := h
  · have := norm_mul_mod_two A⁻¹ e
    rw [norm_inv_eq] at this
    rw [norm_mul_mod_two]
    omega
  · contradiction

def Reduces (u w : FreeGroup α) : Prop := ∀ (t : Prop) [Decidable t] k, Weight t u k →
  ∃ k' < k, Weight t ((if t then w⁻¹ else 1) * u * w) k'

theorem reduces_of_rank_lt (h : Apart p q) (hp : rank s < rank p) (hq : rank s < rank q) :
    Reduces (p⁻¹ * q) (q⁻¹ * s) := by
  intro t _ k hk
  generalize hu : p⁻¹ * q = u at hk
  obtain ⟨ht, A, e, he⟩ | ⟨ht, A, B⟩ := hk <;> obtain rfl := inv_mul_eq_iff_eq_mul.1 hu
  · obtain hz | hz := h.or (z := p * A⁻¹) (z' := p * A⁻¹ * e) (by simp [mul_assoc, he])
    · exact ⟨_, by simpa [mul_assoc] using hz.rank_lt hp,
        by simpa [ht, mul_assoc] using Weight.conj ht (A * (p⁻¹ * s)) e he⟩
    · exact ⟨_, by simpa [mul_assoc] using hz.rank_lt hq,
        by simpa [ht, mul_assoc] using Weight.conj ht (e⁻¹ * (A * (p⁻¹ * s))) e he⟩
  by_cases hz : Apart (p * A⁻¹) (p * (A⁻¹ * B))
  · have : rank (A * (p⁻¹ * s)) < rank B := by simpa [mul_assoc] using hz.rank_lt hq
    exact ⟨_, Nat.add_lt_add_left (Nat.pow_lt_pow_right one_lt_two this) _,
      by simpa [ht, mul_assoc] using Weight.halves ht A (A * (p⁻¹ * s))⟩
  have h₁ : (p * A⁻¹).norm ≠ 0 := fun e => hz (FreeGroup.norm_eq_zero.1 e ▸ apart_one)
  have h₂ := ((h.or (z := p * A⁻¹) (by simp [mul_assoc])).resolve_right hz).norm_eq
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h₂
  have h₃ : 2 ^ (rank p + 1) ≤ 2 ^ rank A := Nat.pow_le_pow_right two_pos (rank_lt (by omega))
  have := Nat.pow_lt_pow_right one_lt_two hp
  exact ⟨2 ^ rank p + 2 ^ rank s, Nat.lt_add_right _ (by omega),
    by simpa [ht, mul_assoc] using Weight.halves ht p s⟩

def Short (x : FreeGroup α) (k : ℕ) : Prop := ∃ A B, x = A⁻¹ * B ∧ Apart A B ∧ rank A < rank B ∧ A.norm = k

theorem short_zero (h : x ≠ 1) : Short x 0 :=
  ⟨1, x, by simp, apart_one, rank_lt (by simpa [Nat.pos_iff_ne_zero]), rfl⟩

theorem Short.le (h : Short x k) : 2 * k ≤ x.norm := by
  obtain ⟨A, B, rfl, h, hr, rfl⟩ := h
  have := mt rank_lt hr.not_gt
  rw [h.norm_eq]
  omega

theorem Short.lt (h : Short x k) (h' : Short x⁻¹ j) : k + j < x.norm := by
  have hk := h.le
  have hj := h'.le
  rw [norm_inv_eq] at hj
  obtain ⟨A, B, rfl, h, hr, rfl⟩ := h
  obtain ⟨A', B', e, h', hr', rfl⟩ := h'
  by_contra! hn
  have hB : B.norm = A'.norm := by have := h.norm_eq; omega
  replace e : A⁻¹ * B = B'⁻¹ * A' := by simpa using congr($e⁻¹)
  obtain rfl : B = A' := toWord_injective
    (List.append_inj_right' (h.toWord_eq.symm.trans (e ▸ h'.symm.toWord_eq)) hB)
  obtain rfl : A = B' := by simpa using e
  omega

theorem reduces_or_short (hu : u ≠ 1) (hw : w ≠ 1) (huw : u * w ≠ 1) : Reduces u w ∨ Reduces w⁻¹ u⁻¹ ∨
    ∃ k, Short u⁻¹ k ∧ Short w k ∧ (u * w).norm + 2 * k = u.norm + w.norm := by
  obtain ⟨p, q, s, rfl, rfl, hpq, hqs, hps⟩ := exists_legs u w
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_rev, inv_inv] at huw ⊢
  obtain h | h | h : rank s < rank p ∧ rank s < rank q ∨ rank p < rank s ∧ rank p < rank q ∨
      rank q < rank p ∧ rank q < rank s := by
    have := rank_ne hu; have := rank_ne hw; have := rank_ne huw; omega
  · exact .inl (reduces_of_rank_lt hpq h.1 h.2)
  · exact .inr (.inl (reduces_of_rank_lt hqs.symm h.1 h.2))
  · exact .inr (.inr ⟨_, ⟨q, p, rfl, hpq.symm, h.1, rfl⟩, ⟨q, s, rfl, hqs, h.2, rfl⟩,
      by rw [hpq.norm_eq, hqs.norm_eq, hps.norm_eq]; omega⟩)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
