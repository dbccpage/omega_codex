import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.PullbackAlongSection

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
variable {n : ℕ}

theorem cl_sa (i : Fin (n + 1)) (l : Fin n) : (i.succAbove l).1 = if l.1 < i.1 then l.1 else l.1 + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

def cl_ext (q i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  ((finSuccEquiv' i).trans σ.optionCongr).trans (finSuccEquiv' q).symm

theorem cl_ext_at (q i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : cl_ext q i σ i = q := by simp [cl_ext]
theorem cl_ext_sa (q i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (l : Fin n) :
    cl_ext q i σ (i.succAbove l) = q.succAbove (σ l) := by simp [cl_ext]

theorem cl_bij (q : Fin (n + 1)) : Function.Bijective fun x : Fin (n + 1) × Equiv.Perm (Fin n) => cl_ext q x.1 x.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
  simp only at h
  have hi : i = i' := (cl_ext q i σ).injective (by rw [cl_ext_at, h, cl_ext_at])
  subst hi
  refine Prod.ext rfl (Equiv.ext fun l => Fin.succAbove_right_injective (p := q) ?_)
  rw [← cl_ext_sa q i, ← cl_ext_sa q i, h]

theorem cl_comp {X : Type} (q i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (x : X) (t : Fin n → X) :
    (Fin.insertNth q x t : Fin (n + 1) → X) ∘ cl_ext q i σ = Fin.insertNth i x (t ∘ σ) := by
  funext l
  refine Fin.succAboveCases i ?_ (fun l => ?_) l
  · simp [cl_ext_at]
  · simp [cl_ext_sa]

theorem cl_mem (q i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (a : ℕ) : cl_ext q i σ ∈ BlockShuffles (n + 1) a ↔
    (∀ l : Fin n, i.1 ≤ l.1 → (l.1 + 1 < a ∨ a ≤ i.1) → q.1 ≤ (σ l).1) ∧
    (∀ l : Fin n, l.1 < i.1 → (i.1 < a ∨ a ≤ l.1) → (σ l).1 < q.1) ∧ σ ∈ BlockShuffles n (if i.1 < a then a - 1 else a) := by
  simp only [BlockShuffles, Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_iff_succAbove i, cl_ext_at, cl_ext_sa, forall_and,
    Fin.succAbove_lt_succAbove_iff, lt_irrefl, false_imp_iff]
  rw [and_left_comm]
  refine and_congr (forall_congr' fun l => ?_) (and_congr (forall_congr' fun l => ?_) (forall_congr' fun l => forall_congr' fun l' => ?_))
  · simp only [Fin.lt_def, cl_sa]; split_ifs <;> omega
  · simp only [Fin.lt_def, cl_sa]; split_ifs <;> omega
  · simp only [Fin.lt_def, cl_sa]; split_ifs <;> omega

theorem cl_split {R X : Type} [AddCommMonoid R] (q i i' : Fin (n + 1)) (b : ℕ) (h1 : i.1 < b + 1) (h2 : ¬ i'.1 < b + 1)
    (H : ∀ (c : Fin (n + 1)) (σ : Equiv.Perm (Fin n)), ((∀ l : Fin n, c.1 ≤ l.1 → (l.1 + 1 < b + 1 ∨ b + 1 ≤ c.1) → q.1 ≤ (σ l).1) ∧
      (∀ l : Fin n, l.1 < c.1 → (c.1 < b + 1 ∨ b + 1 ≤ l.1) → (σ l).1 < q.1)) ↔ c = i ∨ c = i')
    (f : (Fin (n + 1) → X) → R) (x : X) (t : Fin n → X) :
    ∑ π ∈ BlockShuffles (n + 1) (b + 1), f ((Fin.insertNth q x t : Fin (n + 1) → X) ∘ π) =
      ∑ σ ∈ BlockShuffles n b, f (Fin.insertNth i x (t ∘ σ)) + ∑ σ ∈ BlockShuffles n (b + 1), f (Fin.insertNth i' x (t ∘ σ)) := by
  have hne : i ≠ i' := fun h => h2 (h ▸ h1)
  rw [← Finset.sum_ite_mem_eq, ← (cl_bij q).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_add i i' hne]
  · simp only [cl_mem, ← and_assoc, H, cl_comp, true_or, or_true, true_and, if_pos h1, if_neg h2, Nat.add_sub_cancel,
      Finset.sum_ite_mem_eq]
  · intro c _ hc
    simp only [cl_mem, ← and_assoc, H, hc.1, hc.2, or_self, false_and, if_false, Finset.sum_const_zero]
  · simp
  · simp

theorem cl_last {R X : Type} [AddCommMonoid R] (b : Fin n) (f : (Fin (n + 1) → X) → R) (x : X) (t : Fin n → X) :
    ∑ π ∈ BlockShuffles (n + 1) (b + 1), f ((Fin.snoc t x : Fin (n + 1) → X) ∘ π) =
      ∑ σ ∈ BlockShuffles n b, f (Fin.insertNth b.castSucc x (t ∘ σ)) + ∑ σ ∈ BlockShuffles n (b + 1), f (Fin.insertNth (Fin.last n) x (t ∘ σ)) := by
  rw [← Fin.insertNth_last']
  refine cl_split _ _ _ _ (by simp) (by simp) (fun c σ => ?_) f x t
  simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
  have := b.2
  have := c.2
  constructor
  · rintro ⟨h, -⟩
    by_contra hc
    have h' := h ⟨c.1, by omega⟩ le_rfl (by simp only; omega)
    exact absurd (Fin.is_lt _) (not_lt.2 h')
  · intro h
    exact ⟨fun l _ _ => by have := l.2; omega, fun l _ _ => Fin.is_lt _⟩

theorem cl_first {R X : Type} [AddCommMonoid R] (b : Fin n) (f : (Fin (n + 1) → X) → R) (x : X) (t : Fin n → X) :
    ∑ π ∈ BlockShuffles (n + 1) (b + 1), f ((Fin.cons x t : Fin (n + 1) → X) ∘ π) =
      ∑ σ ∈ BlockShuffles n b, f (Fin.insertNth 0 x (t ∘ σ)) + ∑ σ ∈ BlockShuffles n (b + 1), f (Fin.insertNth b.succ x (t ∘ σ)) := by
  rw [← Fin.insertNth_zero']
  refine cl_split _ _ _ _ (by simp) (by simp) (fun c σ => ?_) f x t
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ]
  have := b.2
  have := c.2
  constructor
  · rintro ⟨-, h⟩
    by_contra hc
    have h' := h ⟨c.1 - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
    omega
  · intro h
    exact ⟨fun l _ _ => Nat.zero_le _, fun l _ _ => by omega⟩

theorem insertNth_apply_of_lt_or_gt {X : Type} (i l : Fin (n + 1)) (l' : Fin n) (x : X) (t : Fin n → X)
    (h : (l'.1 = l.1 ∧ l.1 < i.1) ∨ (l'.1 + 1 = l.1 ∧ i.1 < l.1)) : (Fin.insertNth i x t : Fin (n + 1) → X) l = t l' := by
  have : l = i.succAbove l' := Fin.ext (by rw [cl_sa]; split_ifs <;> omega)
  subst this
  simp

theorem cl_iter {X : Type} (x : X) (τ : (Fin n → X) → Fin n → X) (lo hi : ℕ) (h0 : ∀ t i, i.1 = lo → τ t i = x)
    (h1 : ∀ t (i i' : Fin n), lo < i.1 → i.1 < hi → i'.1 + 1 = i.1 → τ t i = t i') (r : ℕ) :
    ∀ t (i : Fin n), lo ≤ i.1 → i.1 < hi → i.1 < lo + r → τ^[r] t i = x := by
  induction r with
  | zero => intro t i; omega
  | succ r ih =>
    intro t i a b c
    rw [Function.iterate_succ_apply']
    by_cases h : i.1 = lo
    · exact h0 _ _ h
    · have := i.2
      rw [h1 _ i ⟨i.1 - 1, by omega⟩ (by omega) b (by simp only; omega)]
      exact ih _ _ (by simp only; omega) (by simp only; omega) (by simp only; omega)

theorem cl_pow {Y R : Type} [TopologicalSpace Y] (ν : LocallyConstant Y R → R) (τ : C(Y, Y)) (h : ∀ ψ, ν ψ = ν (ψ.comap τ)) (r : ℕ) :
    ∀ ψ ψ' : LocallyConstant Y R, (∀ t, ψ' t = ψ (τ^[r] t)) → ν ψ = ν ψ' := by
  induction r with
  | zero => intro ψ ψ' e; congr 1; ext t; exact (e t).symm
  | succ r ih =>
    intro ψ ψ' e
    rw [h ψ]
    exact ih _ _ fun t => by rw [e, Function.iterate_succ_apply']; rfl
end ProPGrothendieck.CuspidalExtension
