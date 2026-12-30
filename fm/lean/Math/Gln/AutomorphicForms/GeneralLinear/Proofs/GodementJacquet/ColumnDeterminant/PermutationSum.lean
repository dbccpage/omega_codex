import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ColumnDeterminant.OrderedProduct

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion

variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

def Adj (M : Fin n → Fin n → Fin n → R) : Prop := ∀ i i' : Fin n, i'.val = i.val + 1 → ∀ r s p q,
  M i r p * M i' s q - M i s p * M i' r q + M i r q * M i' s p - M i s q * M i' r p = 0

theorem bracket {M : Fin n → Fin n → Fin n → R} (hM : Adj M) (i i' : Fin n) (h : i'.val = i.val + 1)
    (c b : Fin n → Fin n) :
    P M c b - P M (c ∘ Equiv.swap i i') b + P M c (b ∘ Equiv.swap i i')
      - P M (c ∘ Equiv.swap i i') (b ∘ Equiv.swap i i') = 0 := by
  obtain ⟨l1, l2, ⟨m1, m2, m3, m4⟩, hs⟩ := P_split (R := R) i i' h
  have sw : ∀ l : List (Fin n), i ∉ l → i' ∉ l → ∀ k ∈ l, Equiv.swap i i' k = k := by
    intro l h1 h2 k hk
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h1 (e ▸ hk)) (fun e => h2 (e ▸ hk))
  have c2 : ∀ l : List (Fin n), i ∉ l → i' ∉ l →
      (l.map fun k => M k ((c ∘ Equiv.swap i i') k) (b k)) = l.map fun k => M k (c k) (b k) := by
    intro l h1 h2
    exact List.map_congr_left fun k hk => by simp [sw l h1 h2 k hk]
  have c3 : ∀ l : List (Fin n), i ∉ l → i' ∉ l →
      (l.map fun k => M k (c k) ((b ∘ Equiv.swap i i') k)) = l.map fun k => M k (c k) (b k) := by
    intro l h1 h2
    exact List.map_congr_left fun k hk => by simp [sw l h1 h2 k hk]
  have c4 : ∀ l : List (Fin n), i ∉ l → i' ∉ l →
      (l.map fun k => M k ((c ∘ Equiv.swap i i') k) ((b ∘ Equiv.swap i i') k)) = l.map fun k => M k (c k) (b k) := by
    intro l h1 h2
    exact List.map_congr_left fun k hk => by simp [sw l h1 h2 k hk]
  unfold P
  rw [hs, hs, hs, hs, c2 l1 m1 m2, c2 l2 m3 m4, c3 l1 m1 m2, c3 l2 m3 m4, c4 l1 m1 m2, c4 l2 m3 m4]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [← sub_mul, ← add_mul, ← sub_mul, ← mul_sub, ← mul_add, ← mul_sub, hM i i' h, mul_zero, zero_mul]

theorem reidx (M : Fin n → Fin n → Fin n → R) (a b : Fin n → Fin n) {i i' : Fin n} (hne : i ≠ i') :
    ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • P M ((a ∘ σ) ∘ Equiv.swap i i') b = - F M a b := by
  unfold F
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i i')) _ _ fun σ => ?_
  have : (a ∘ σ) ∘ Equiv.swap i i' = a ∘ ⇑(σ * Equiv.swap i i') := by ext; simp
  simp [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]

theorem F_adj {M : Fin n → Fin n → Fin n → R} (hM : Adj M) (i i' : Fin n) (h : i'.val = i.val + 1)
    (a b : Fin n → Fin n) : F M a (b ∘ Equiv.swap i i') = - F M a b := by
  have hne : i ≠ i' := fun e => by rw [e] at h; omega
  have h0 : ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • (P M (a ∘ σ) b - P M ((a ∘ σ) ∘ Equiv.swap i i') b
      + P M (a ∘ σ) (b ∘ Equiv.swap i i') - P M ((a ∘ σ) ∘ Equiv.swap i i') (b ∘ Equiv.swap i i')) = 0 :=
    Finset.sum_eq_zero fun σ _ => by rw [bracket hM i i' h, smul_zero]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, reidx M a _ hne] at h0
  change F M a b - - F M a b + F M a (b ∘ Equiv.swap i i') - - F M a (b ∘ Equiv.swap i i') = 0 at h0
  have : F M a b + F M a (b ∘ Equiv.swap i i') = 0 := by
    apply two_zero
    rw [eq_neg_iff_add_eq_zero, ← h0]; abel
  exact eq_neg_of_add_eq_zero_right this

theorem F_right {M : Fin n → Fin n → Fin n → R} (hM : Adj M) (a : Fin n → Fin n) (τ : Equiv.Perm (Fin n)) :
    ∀ b : Fin n → Fin n, F M a (b ∘ τ) = (τ.sign : ℤ) • F M a b := by
  rcases n with _ | m
  · intro b
    have : τ = 1 := Subsingleton.elim _ _
    subst this; simp
  have hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hτ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro b
    rw [F_adj hM j.castSucc j.succ (by simp), Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
    simp
  | one => intro b; simp
  | mul x y _ _ hx hy =>
    intro b
    have : b ∘ ⇑(x * y) = (b ∘ x) ∘ y := by ext; simp
    rw [this, hy, hx, smul_smul, Equiv.Perm.sign_mul, Units.val_mul, mul_comm]

theorem F_right_zero {M : Fin n → Fin n → Fin n → R} (hM : Adj M) (a b : Fin n → Fin n)
    (h : ¬ Function.Injective b) : F M a b = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  have h1 : b ∘ (Equiv.swap i j) = b := by
    ext k
    by_cases hi : k = i
    · subst hi; simp [hij]
    by_cases hj : k = j
    · subst hj; simp [hij]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h2 := F_right hM a (Equiv.swap i j) b
  rw [h1, Equiv.Perm.sign_swap hne] at h2
  exact two_zero (by simpa using h2)

theorem sum_perm {A : Type} [AddCommMonoid A] (g : (Fin n → Fin n) → A) (h : ∀ f, ¬ Function.Injective f → g f = 0) :
    ∑ f, g f = ∑ τ : Equiv.Perm (Fin n), g τ := by
  symm
  refine Fintype.sum_of_injective (fun τ : Equiv.Perm (Fin n) => (τ : Fin n → Fin n)) DFunLike.coe_injective _ _ ?_ fun _ => rfl
  intro f hf
  apply h
  intro hi
  exact hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi), rfl⟩

end GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion
