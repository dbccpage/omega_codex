import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

namespace CurvePart1

variable {X A : Type} [AddCommGroup A] {G : ℕ}

private lemma h_pos_iff_mem_sums (M : Sys X A G) (n : ℕ) (a : A) :
    0 < M.h n a ↔ a ∈ sums M.φ n := by
  rw [M.pos]
  simp only [sums, Set.mem_ofPred_eq, Nat.cast_inj]

private lemma h_succ_bounds (M : Sys X A G) (n : ℕ) (a : A) (P : X) :
    M.h n (a - M.φ P) ≤ M.h ((n + 1 : ℕ) : ℤ) a ∧
      M.h ((n + 1 : ℕ) : ℤ) a ≤ M.h n (a - M.φ P) + 1 := by
  have key := M.step ((n + 1 : ℕ) : ℤ) a P
  simpa using key

private lemma h_succ_eq_iff (M : Sys X A G) (n : ℕ) (a : A) (P : X) :
    M.h n (a - M.φ P) = M.h ((n + 1 : ℕ) : ℤ) a ↔
      ∀ T : Multiset X, T.card = n + 1 → (T.map M.φ).sum = a → P ∈ T := by
  have key := M.base ((n + 1 : ℕ) : ℤ) a P
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega] at key
  rw [key]
  refine forall_congr' fun T => ?_
  rw [Nat.cast_inj]

private lemma h_eq_of_add_eq (M : Sys X A G) (n m : ℤ) (hnm : n + m = 2 * (G : ℤ) - 2) (a : A) :
    (M.h n a : ℤ) = M.h m (M.k - a) + n + 1 - G := by
  have key := M.rr n a
  rwa [show 2 * (G : ℤ) - 2 - n = m by omega] at key

private lemma sums_top {g : ℕ} (M : Sys X A (g + 1)) : sums M.φ (g + 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  rw [← h_pos_iff_mem_sums]
  have key := h_eq_of_add_eq M ((g + 1 : ℕ) : ℤ) ((g : ℤ) - 1) (by push_cast; ring) a
  push_cast at key ⊢
  omega

private lemma mem_sums_iff_sub {g : ℕ} (M : Sys X A (g + 1)) (a : A) :
    a ∈ sums M.φ g ↔ M.k - a ∈ sums M.φ g := by
  rw [← h_pos_iff_mem_sums, ← h_pos_iff_mem_sums]
  have key := h_eq_of_add_eq M (g : ℤ) (g : ℤ) (by push_cast; ring) a
  push_cast at key
  omega

private lemma eq_of_h_eq_one (M : Sys X A G) {T T' : Multiset X}
    (h : M.h T.card (T.map M.φ).sum = 1) (hc : T'.card = T.card)
    (hs : (T'.map M.φ).sum = (T.map M.φ).sum) : T' = T := by
  classical
  induction T' using Multiset.induction_on generalizing T with
  | empty =>
    exact (Multiset.card_eq_zero.mp (by simpa using hc.symm)).symm
  | cons P T' ih =>
    have hT : T.card = T'.card + 1 := by simp at hc; omega
    have hone : M.h ((T'.card + 1 : ℕ) : ℤ) (T.map M.φ).sum = 1 := by rwa [← hT]
    have hlow : 0 < M.h T'.card ((T.map M.φ).sum - M.φ P) := by
      rw [h_pos_iff_mem_sums]
      exact ⟨T', rfl, by rw [← hs]; simp⟩
    have hb := h_succ_bounds M T'.card (T.map M.φ).sum P
    have heq : M.h T'.card ((T.map M.φ).sum - M.φ P) = M.h ((T'.card + 1 : ℕ) : ℤ) (T.map M.φ).sum := by
      omega
    have hPT : P ∈ T := (h_succ_eq_iff M T'.card (T.map M.φ).sum P).mp heq T hT rfl
    obtain ⟨T₀, rfl⟩ : ∃ T₀, T = P ::ₘ T₀ := ⟨_, (Multiset.cons_erase hPT).symm⟩
    have hc₀ : T₀.card = T'.card := by simp at hT; omega
    simp only [Multiset.map_cons, Multiset.sum_cons, add_sub_cancel_left] at hs heq hone
    rw [ih (T := T₀) (by rw [hc₀, heq, hone]) hc₀.symm (add_left_cancel hs)]

private lemma meet {g : ℕ} (M : Sys X A (g + 1)) {T : Multiset X} (hc : T.card = g + 1) :
    (∀ P, (T.map M.φ).sum - M.φ P ∈ sums M.φ g) ∨
      (M.h (g + 1) (T.map M.φ).sum = 1 ∧
        ∀ P, (T.map M.φ).sum - M.φ P ∈ sums M.φ g ↔ P ∈ T) := by
  have hpos : 0 < M.h ((g + 1 : ℕ) : ℤ) (T.map M.φ).sum :=
    (h_pos_iff_mem_sums M (g + 1) _).mpr ⟨T, hc, rfl⟩
  push_cast at hpos
  by_cases hone : M.h (g + 1) (T.map M.φ).sum = 1
  · refine Or.inr ⟨hone, fun P => ?_⟩
    have hb := h_succ_bounds M g (T.map M.φ).sum P
    have he := h_succ_eq_iff M g (T.map M.φ).sum P
    push_cast at hb he
    rw [← h_pos_iff_mem_sums]
    constructor
    · intro hP
      exact he.mp (by omega) T hc rfl
    · intro hP
      have hall : ∀ T' : Multiset X, T'.card = g + 1 → (T'.map M.φ).sum = (T.map M.φ).sum → P ∈ T' :=
        fun T' hc' hs' => by
          rwa [eq_of_h_eq_one M (by rw [hc]; push_cast; exact hone) (hc'.trans hc.symm) hs']
      have := he.mpr hall
      omega
  · refine Or.inl fun P => ?_
    have hb := h_succ_bounds M g (T.map M.φ).sum P
    push_cast at hb
    rw [← h_pos_iff_mem_sums]
    omega

private lemma finite_or_all {g : ℕ} (M : Sys X A (g + 1)) (a : A) :
    {P | a + M.φ P ∈ sums M.φ g}.Finite ∨ ∀ P, a + M.φ P ∈ sums M.φ g := by
  classical
  obtain ⟨T, hc, hs⟩ : M.k - a ∈ sums M.φ (g + 1) := by rw [sums_top]; trivial
  have hsymm : ∀ P, a + M.φ P ∈ sums M.φ g ↔ (T.map M.φ).sum - M.φ P ∈ sums M.φ g := fun P => by
    rw [mem_sums_iff_sub, hs, sub_add_eq_sub_sub]
  rcases meet M hc with hall | ⟨_, hiff⟩
  · exact Or.inr fun P => (hsymm P).mpr (hall P)
  · refine Or.inl ((Finset.finite_toSet T.toFinset).subset fun P hP => ?_)
    simpa using (hiff P).mp ((hsymm P).mp hP)

private lemma succ_le_h_of_forall (M : Sys X A G) (n : ℕ) :
    ∀ (m : ℕ) (b : A), (∀ y ∈ sums M.φ m, b - y ∈ sums M.φ n) →
      m + 1 ≤ M.h ((n + m : ℕ) : ℤ) b := by
  classical
  have := M.unc
  intro m
  induction m with
  | zero =>
    intro b hb
    have h0 : b - 0 ∈ sums M.φ n := hb 0 ⟨0, rfl, by simp⟩
    rw [sub_zero, ← h_pos_iff_mem_sums] at h0
    simp only [Nat.add_zero]
    omega
  | succ m ih =>
    intro b hb
    have hlow : ∀ P, m + 1 ≤ M.h ((n + m : ℕ) : ℤ) (b - M.φ P) := fun P =>
      ih _ fun y ⟨U, hU, hy⟩ => by
        have := hb (M.φ P + y) ⟨P ::ₘ U, by simp [hU], by simp [hy]⟩
        rwa [sub_add_eq_sub_sub] at this
    obtain ⟨P₀⟩ : Nonempty X := inferInstance
    have hpos : 0 < M.h ((n + m + 1 : ℕ) : ℤ) b := by
      have := (h_succ_bounds M (n + m) b P₀).1
      have := hlow P₀
      omega
    obtain ⟨T₀, hc₀, hs₀⟩ := (h_pos_iff_mem_sums M _ b).mp hpos
    obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset T₀.toFinset
    have hne : M.h ((n + m : ℕ) : ℤ) (b - M.φ P) ≠ M.h ((n + m + 1 : ℕ) : ℤ) b := fun he =>
      hP (by simpa using (h_succ_eq_iff M (n + m) b P).mp he T₀ hc₀ hs₀)
    have hb' := h_succ_bounds M (n + m) b P
    have := hlow P
    rw [show n + (m + 1) = n + m + 1 by omega]
    omega

private lemma mem_sums_iff_forall {g : ℕ} (M : Sys X A (g + 1)) {r m : ℕ} (h : r + m = g) (a : A) :
    a ∈ sums M.φ r ↔ ∀ y ∈ sums M.φ m, a + y ∈ sums M.φ g := by
  constructor
  · rintro ⟨T, hT, rfl⟩ y ⟨U, hU, rfl⟩
    exact ⟨T + U, by simp [hT, hU, h], by simp⟩
  · intro hall
    have hle := succ_le_h_of_forall M g m (M.k - a) fun y hy => by
      have := (mem_sums_iff_sub M (a + y)).mp (hall y hy)
      rwa [sub_add_eq_sub_sub] at this
    have key := h_eq_of_add_eq M ((g + m : ℕ) : ℤ) r (by push_cast; omega) (M.k - a)
    rw [sub_sub_cancel] at key
    rw [← h_pos_iff_mem_sums]
    push_cast at key hle
    omega

private lemma exists_neg (M : Sys X A G) : ∃ N : Sys X A G, N.φ = fun P => -M.φ P := by
  have hsum : ∀ (T : Multiset X) (a : A), (T.map fun P => -M.φ P).sum = a ↔ (T.map M.φ).sum = -a :=
    fun T a => by rw [Multiset.sum_map_neg, neg_eq_iff_eq_neg]
  refine ⟨
    { φ := fun P => -M.φ P
      k := -M.k
      h := fun n a => M.h n (-a)
      unc := M.unc
      inj := fun P Q hPQ => M.inj (neg_inj.mp hPQ)
      pos := fun n a => by simp only [M.pos, hsum]
      step := fun n a P => by
        have e : -(a - -M.φ P) = -a - M.φ P := by abel
        simp only [e]
        exact M.step n (-a) P
      base := fun n a P => by
        have e : -(a - -M.φ P) = -a - M.φ P := by abel
        simp only [e, hsum]
        exact M.base n (-a) P
      rr := fun n a => by
        have e : -(-M.k - a) = M.k - -a := by abel
        simp only [e]
        exact M.rr n (-a) }, rfl⟩

end CurvePart1

open CurvePart1 in
theorem curve_lemma1 : DivisorClassSystemLemmasOf := fun {_} =>
  { Sys_sums_top := fun M => sums_top M
    Sys_symm := fun M a => mem_sums_iff_sub M a
    Sys_unique := fun M _ _ h hc hs => eq_of_h_eq_one M h hc hs
    Sys_meet := fun M _ hc => meet M hc
    Sys_finite_or_all := fun M a => finite_or_all M a
    Sys_mem_iff := fun M _ _ h a => mem_sums_iff_forall M h a
    Sys_exists_neg := fun M => exists_neg M }

end AbcNumberFields.Torelli
