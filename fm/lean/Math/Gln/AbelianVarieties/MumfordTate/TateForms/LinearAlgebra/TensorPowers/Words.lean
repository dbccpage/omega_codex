import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open Matrix

namespace MumfordTateTateForms

namespace CyclicModuleMatrices

open scoped Classical

variable {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}

abbrev R0 (n : ℕ) {J : Type} (j : J → ℕ) : Type :=
  Σ p : (Σ i : J, Fin (j i + 1)), (Fin (p.2 : ℕ) → Fin n)

def L (x : R0 n j) : List (Fin n) := List.ofFn x.2

lemma L_length (x : R0 n j) : (L x).length = x.1.2 := by simp [L]

lemma R0_le (x : R0 n j) : (x.1.2 : ℕ) ≤ j x.1.1 := Nat.lt_succ_iff.mp x.1.2.isLt

lemma word_index_ext {x y : R0 n j} (h1 : x.1.1 = y.1.1) (h2 : L x = L y) : x = y := by
  obtain ⟨⟨i, k⟩, f⟩ := x
  obtain ⟨⟨i', k'⟩, g⟩ := y
  dsimp only at h1
  subst h1
  have hk : k = k' := by
    apply Fin.ext
    have := congrArg List.length h2
    simpa [L] using this
  subst hk
  have : f = g := List.ofFn_injective h2
  subst this
  rfl

def mk (i : J) (l : List (Fin n)) (h : l.length ≤ j i) : R0 n j :=
  ⟨⟨i, ⟨l.length, Nat.lt_succ_of_le h⟩⟩, l.get⟩

@[simp] lemma mk_fst (i : J) (l : List (Fin n)) (h : l.length ≤ j i) : (mk i l h).1.1 = i := rfl
@[simp] lemma mk_len (i : J) (l : List (Fin n)) (h : l.length ≤ j i) :
    ((mk i l h).1.2 : ℕ) = l.length := rfl
@[simp] lemma L_mk (i : J) (l : List (Fin n)) (h : l.length ≤ j i) : L (mk i l h) = l :=
  List.ofFn_get l

def tl (x : R0 n j) : R0 n j :=
  mk x.1.1 (L x).tail (by rw [List.length_tail, L_length]; have := R0_le x; omega)

@[simp] lemma tail_fst (x : R0 n j) : (tl x).1.1 = x.1.1 := rfl
@[simp] lemma L_tl (x : R0 n j) : L (tl x) = (L x).tail := L_mk _ _ _
lemma tail_length₂ (x : R0 n j) : ((tl x).1.2 : ℕ) = (L x).tail.length := rfl

def cn (ι : Σ i : J, Fin (j i)) (a : Fin n) (z : R0 n j) : R0 n j :=
  mk ι.1 ((a :: L z).take (j ι.1)) (by simp)

variable {S : Type} [CommRing S]

def P (M : Matrix (Fin n) (Fin n) S) : List (Fin n) → List (Fin n) → S
  | [], [] => 1
  | a :: u, b :: w => M a b * P M u w
  | [], _ :: _ => 0
  | _ :: _, [] => 0

@[simp] lemma P_nil_nil (M : Matrix (Fin n) (Fin n) S) : P M [] [] = 1 := rfl
@[simp] lemma P_cons_cons (M : Matrix (Fin n) (Fin n) S) (a b : Fin n) (u w : List (Fin n)) :
    P M (a :: u) (b :: w) = M a b * P M u w := rfl
@[simp] lemma P_nil_cons (M : Matrix (Fin n) (Fin n) S) (b : Fin n) (w : List (Fin n)) :
    P M [] (b :: w) = 0 := rfl
@[simp] lemma P_cons_nil (M : Matrix (Fin n) (Fin n) S) (a : Fin n) (u : List (Fin n)) :
    P M (a :: u) [] = 0 := rfl

lemma P_len (M : Matrix (Fin n) (Fin n) S) :
    ∀ {l1 l2 : List (Fin n)}, l1.length ≠ l2.length → P M l1 l2 = 0
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: u, _ :: w, h => by
    rw [P_cons_cons, P_len M (l1 := u) (l2 := w) (by simpa using h), mul_zero]

lemma P_ofFn (M : Matrix (Fin n) (Fin n) S) : ∀ (m : ℕ) (f g : Fin m → Fin n),
    P M (List.ofFn f) (List.ofFn g) = ∏ s, M (f s) (g s)
  | 0, f, g => by simp
  | m + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, P_cons_cons, P_ofFn M m, Fin.prod_univ_succ]

def K (M : Matrix (Fin n) (Fin n) S) (p : Σ i : J, Fin (j i + 1)) :
    Matrix (Fin (p.2 : ℕ) → Fin n) (Fin (p.2 : ℕ) → Fin n) S :=
  Matrix.of fun f g => ∏ s, M (f s) (g s)

lemma K_one (p : Σ i : J, Fin (j i + 1)) : K (1 : Matrix (Fin n) (Fin n) S) p = 1 := by
  ext f g
  simp only [K, of_apply, Matrix.one_apply]
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨s, hs⟩ : ∃ s, f s ≠ g s := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

lemma K_mul (M N : Matrix (Fin n) (Fin n) S) (p : Σ i : J, Fin (j i + 1)) :
    K (M * N) p = K M p * K N p := by
  ext f h
  simp only [K, of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

noncomputable def th (S : Type) [CommRing S] :
    Matrix (Fin n) (Fin n) S →* Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S where
  toFun M := fromBlocks (blockDiagonal' (fun p => K M p)) 0 0 1
  map_one' := by
    simp only [K_one]
    exact (congrArg (fun X => fromBlocks X 0 0 (1 : Matrix (Fin 3) (Fin 3) S))
      blockDiagonal'_one).trans fromBlocks_one
  map_mul' M N := by
    simp only [K_mul, blockDiagonal'_mul, fromBlocks_multiply]
    simp

lemma wordMatrix_inl_inl (M : Matrix (Fin n) (Fin n) S) (x y : R0 n j) :
    th S M (Sum.inl x) (Sum.inl y) = if x.1.1 = y.1.1 then P M (L x) (L y) else 0 := by
  rw [show th S M (Sum.inl x) (Sum.inl y) = blockDiagonal' (fun p => K M p) x y from rfl]
  obtain ⟨⟨i, k⟩, f⟩ := x
  obtain ⟨⟨i', k'⟩, g⟩ := y
  by_cases hi : i = i'
  · subst hi
    by_cases hk : k = k'
    · subst hk
      rw [blockDiagonal'_apply_eq, if_pos rfl]
      simp only [K, of_apply, L, P_ofFn]
    · rw [blockDiagonal'_apply_ne (fun p => K M p) f g
        (show (⟨i, k⟩ : Σ i : J, Fin (j i + 1)) ≠ ⟨i, k'⟩ from
          fun h => hk (eq_of_heq (Sigma.mk.inj h).2)), if_pos rfl, P_len]
      simp only [L, List.length_ofFn]
      exact fun h => hk (Fin.ext h)
  · rw [blockDiagonal'_apply_ne (fun p => K M p) f g
      (show (⟨i, k⟩ : Σ i : J, Fin (j i + 1)) ≠ ⟨i', k'⟩ from fun h => hi (congrArg Sigma.fst h)),
      if_neg hi]

lemma th_lr (M : Matrix (Fin n) (Fin n) S) (x : R0 n j) (t : Fin 3) :
    th (j := j) S M (Sum.inl x) (Sum.inr t) = 0 := rfl
lemma wordMatrix_inr_inl (M : Matrix (Fin n) (Fin n) S) (t : Fin 3) (x : R0 n j) :
    th (j := j) S M (Sum.inr t) (Sum.inl x) = 0 := rfl
lemma wordMatrix_inr_inr (M : Matrix (Fin n) (Fin n) S) (s t : Fin 3) :
    th (n := n) (j := j) S M (Sum.inr s) (Sum.inr t) = (1 : Matrix (Fin 3) (Fin 3) S) s t := rfl


noncomputable def A (ι : Σ i : J, Fin (j i)) (a : Fin n) : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) ℤ :=
  Matrix.of fun r r' => match r, r' with
    | Sum.inl x, Sum.inl y =>
      if x.1.1 = ι.1 ∧ y.1.1 = ι.1 ∧ (y.1.2 : ℕ) = ι.2 ∧ L x = a :: L y then 1 else 0
    | _, _ => 0

lemma consMatrix_inl_inl (ι : Σ i : J, Fin (j i)) (a : Fin n) (x y : R0 n j) :
    A ι a (Sum.inl x) (Sum.inl y) =
      if x.1.1 = ι.1 ∧ y.1.1 = ι.1 ∧ (y.1.2 : ℕ) = ι.2 ∧ L x = a :: L y then 1 else 0 := rfl
@[simp] lemma A_lr (ι : Σ i : J, Fin (j i)) (a : Fin n) (x : R0 n j) (t : Fin 3) :
    A ι a (Sum.inl x) (Sum.inr t) = 0 := rfl
@[simp] lemma A_r (ι : Σ i : J, Fin (j i)) (a : Fin n) (t : Fin 3) (r : R0 n j ⊕ Fin 3) :
    A ι a (Sum.inr t) r = 0 := by cases r <;> rfl

lemma A_sq (ι : Σ i : J, Fin (j i)) (a b : Fin n) : A ι a * A ι b = 0 := by
  ext r r''
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r' _ => ?_
  rcases r with x | t
  · rcases r' with y | t'
    · rcases r'' with z | t''
      · rw [consMatrix_inl_inl, consMatrix_inl_inl]
        split_ifs with h1 h2
        · exfalso
          have e1 := congrArg List.length h2.2.2.2
          simp only [List.length_cons, L_length] at e1
          have e2 := h1.2.2.1
          have e3 := h2.2.2.1
          omega
        all_goals simp
      · rw [A_lr, mul_zero]
    · rw [A_r, mul_zero]
  · rw [A_r, zero_mul]

def lv0 : R0 n j ⊕ Fin 3 → ℕ := Sum.elim (fun x => (x.1.2 : ℕ)) (fun _ => 0)
def co0 : R0 n j ⊕ Fin 3 → ℕ := Sum.elim (fun x => j x.1.1 - (x.1.2 : ℕ)) (fun _ => 0)

lemma A_supp (ι : Σ i : J, Fin (j i)) : ∃ k, ∀ a r r', |A ι a r r'| ≤ 1 ∧ (A ι a r r' ≠ 0 →
    r ∉ Set.range (Sum.inr : Fin 3 → R0 n j ⊕ Fin 3) ∧
    r' ∉ Set.range (Sum.inr : Fin 3 → R0 n j ⊕ Fin 3) ∧
    lv0 r = k + 1 ∧ lv0 r' = k ∧ co0 r' = co0 r + 1) := by
  refine ⟨ι.2, fun a r r' => ?_⟩
  rcases r with x | t
  · rcases r' with y | t'
    · rw [consMatrix_inl_inl]
      split_ifs with h
      · refine ⟨by simp, fun _ => ⟨by simp, by simp, ?_⟩⟩
        obtain ⟨h1, h2, h3, h4⟩ := h
        have e := congrArg List.length h4
        simp only [List.length_cons, L_length] at e
        have hlt := ι.2.isLt
        simp only [lv0, co0, Sum.elim_inl, h1, h2]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · simp
    · simp
  · simp

lemma A_col (ι : Σ i : J, Fin (j i)) (a : Fin n) (y : R0 n j) (hy1 : y.1.1 = ι.1)
    (hy2 : (y.1.2 : ℕ) = ι.2) (h : (a :: L y).length ≤ j ι.1) :
    A ι a *ᵥ Pi.single (Sum.inl y) 1 = Pi.single (Sum.inl (mk ι.1 (a :: L y) h)) 1 := by
  funext r
  rw [mulVec_single_one]
  rcases r with x | t
  · simp only [col_apply, consMatrix_inl_inl, Pi.single_apply, Sum.inl.injEq]
    by_cases hx : x = mk ι.1 (a :: L y) h
    · subst hx; simp [hy1, hy2]
    · rw [if_neg hx, if_neg]
      rintro ⟨h1, -, -, h2⟩
      exact hx (word_index_ext (by simpa using h1) (by simpa using h2))
  · simp [col_apply, Pi.single_apply]

lemma A_inj (ι : Σ i : J, Fin (j i)) : ∃ r', ∃ r : Fin n ↪ R0 n j ⊕ Fin 3, ∀ a,
    A ι a *ᵥ Pi.single r' 1 = Pi.single (r a) 1 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨a0⟩⟩
  · exact ⟨Sum.inr 0, Function.Embedding.ofIsEmpty, fun a => isEmptyElim a⟩
  · have hlt := ι.2.isLt
    obtain ⟨y, hy1, hy2⟩ : ∃ y : R0 n j, y.1.1 = ι.1 ∧ (y.1.2 : ℕ) = ι.2 :=
      ⟨mk ι.1 (List.replicate ι.2 a0) (by rw [List.length_replicate]; omega), rfl, by simp⟩
    have h0 : ∀ a : Fin n, (a :: L y).length ≤ j ι.1 := fun a => by
      rw [List.length_cons, L_length, hy2]; omega
    refine ⟨Sum.inl y, ⟨fun a => Sum.inl (mk ι.1 (a :: L y) (h0 a)), ?_⟩,
      fun a => A_col ι a y hy1 hy2 (h0 a)⟩
    intro a b hab
    have := congrArg L (Sum.inl.inj hab)
    simp only [L_mk, List.cons.injEq] at this
    exact this.1

lemma A_gen (r : R0 n j ⊕ Fin 3) :
    lv0 r = 0 ∨ ∃ ι a r', A ι a *ᵥ Pi.single r' 1 = Pi.single r 1 := by
  rcases r with x | t
  · rcases hL : L x with _ | ⟨c, u⟩
    · left
      have := L_length x
      rw [hL] at this
      simp only [lv0, Sum.elim_inl]
      simp at this
      omega
    · right
      have hx := R0_le x
      have e := L_length x
      rw [hL] at e
      simp only [List.length_cons] at e
      have hu : u.length < j x.1.1 := by omega
      refine ⟨⟨x.1.1, ⟨u.length, hu⟩⟩, c, Sum.inl (mk x.1.1 u hu.le), ?_⟩
      rw [A_col _ c _ rfl (by simp) (by simp; omega)]
      congr 2
      exact word_index_ext (by simp) (by simp [hL])
  · left; rfl


end CyclicModuleMatrices

end MumfordTateTateForms
