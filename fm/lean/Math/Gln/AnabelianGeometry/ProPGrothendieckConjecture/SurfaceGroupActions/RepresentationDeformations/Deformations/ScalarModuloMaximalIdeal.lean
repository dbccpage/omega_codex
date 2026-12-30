import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable (p) in
def openBallAddSubgroup {r : ℝ} (h : 0 < r) : AddSubgroup ℂ_[p] where
  carrier := {x | ‖x‖ < r}
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
  zero_mem' := by simpa
  neg_mem' a := by simpa using a
theorem exists_lt_norm_lt_one {θ : ℝ} (h : θ < 1) : ∃ u : ℂ_[p], θ < ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨y, a, b⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  obtain ⟨N, c⟩ := exists_pow_lt_of_lt_one a h
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (n := N) (Nat.pos_of_ne_zero fun e => by rw [e, pow_zero] at c; linarith)
  rw [norm_pow] at b c
  exact ⟨u, lt_of_pow_lt_pow_left₀ N (norm_nonneg _) c, lt_of_pow_lt_pow_left₀ N zero_le_one (by rwa [one_pow])⟩
theorem exists_norm_sub_eq_one_of_finset₂ (s : Finset ℂ_[p]) (h : ∀ x ∈ s, ‖x‖ ≤ 1) (o : s.Nonempty) : ∃ y, ∀ x ∈ s, ‖y - x‖ = 1 := by
  obtain ⟨y, e⟩ := IsAlgClosed.exists_root (∏ x ∈ s, (Polynomial.X - Polynomial.C x) - Polynomial.C 1) (by
    have : 0 < (∏ x ∈ s, (Polynomial.X - Polynomial.C x)).degree := by simpa [Polynomial.degree_prod] using o
    rw [Polynomial.degree_sub_C this]; exact this.ne')
  have e : ∏ x ∈ s, ‖y - x‖ = ∏ x ∈ s, 1 := by rw [← norm_prod]; simpa [Polynomial.eval_prod, sub_eq_zero] using congrArg norm (by simpa [Polynomial.eval_prod, sub_eq_zero] using e : ∏ x ∈ s, (y - x) = 1)
  have y1 : ‖y‖ ≤ 1 := not_lt.1 fun c => (Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => one_pos) (fun x u => not_le.1 fun d => by
    have := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel] at this
    exact (this.trans (max_le d (h x u))).not_gt c) o).ne' e
  have l : ∀ x ∈ s, ‖y - x‖ ≤ 1 := fun x u => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le y1 (by rw [norm_neg]; exact h x u))
  refine ⟨y, fun x u => (l x u).eq_of_not_lt fun c => (Finset.prod_lt_prod₀ (fun z v => ?_) l ⟨x, u, c⟩).ne e⟩
  exact (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (by rw [e]; simp) z v)
theorem exists_norm_eq_one_pairwise_norm_sub_eq_one (m : Type) [Finite m] : ∃ x : m → ℂ_[p], (∀ j, ‖x j‖ = 1) ∧ ∀ j l, j ≠ l → ‖x j - x l‖ = 1 := by
  classical
  induction m using Finite.induction_empty_option with
  | of_equiv e h => exact let ⟨x, a, b⟩ := h; ⟨x ∘ e.symm, fun _ => a _, fun _ _ u => b _ _ (e.symm.injective.ne u)⟩
  | h_empty => exact ⟨nofun, nofun, nofun⟩
  | h_option h =>
    obtain ⟨x, a, b⟩ := h
    obtain ⟨y, c⟩ := exists_norm_sub_eq_one_of_finset₂ (insert 0 (Finset.univ.image x)) (by simp [a]) (by simp)
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, forall_eq_or_imp, sub_zero, forall_exists_index, forall_apply_eq_imp_iff] at c
    refine ⟨(·.elim y x), by rintro (_ | _) <;> simp [a, c], ?_⟩
    rintro (_ | j) (_ | l) u
    exacts [(u rfl).elim, c.2 l, (norm_sub_rev _ _).trans (c.2 j), b j l fun e => u (congrArg _ e)]
theorem norm_le_of_norm_sub_scalar_mulVec_le {a : Matrix n n ℂ_[p]} {u x : ℂ_[p]} (h : ∀ k l, ‖(a - 1) k l‖ < ‖u‖) (x1 : ‖x‖ = 1) {y : n → ℂ_[p]} {r : ℝ} (r0 : 0 ≤ r)
    (w : ∀ k, ‖((a - scalar n (1 + u * x)) *ᵥ y) k‖ ≤ ‖u‖ * r) (k) : ‖y k‖ ≤ r := by
  have : Nonempty n := ⟨k⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun j => ‖y j‖
  refine (m k).trans (not_lt.1 fun c => ?_)
  have u0 := (norm_nonneg _).trans_lt (h k k)
  have : ∑ l, (a - 1) j l * y l - ((a - scalar n (1 + u * x)) *ᵥ y) j ∈ openBallAddSubgroup p (mul_pos u0 (r0.trans_lt c)) :=
    sub_mem (sum_mem fun l _ => (norm_mul _ _).trans_lt ((mul_le_mul_of_nonneg_left (m l) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (h j l) (r0.trans_lt c))))
      ((w j).trans_lt (mul_lt_mul_of_pos_left c u0))
  rw [show ∑ l, (a - 1) j l * y l = ((a - 1) *ᵥ y) j from rfl, show _ - _ = u * x * y j by simp [sub_mulVec, scalar_apply]; ring] at this
  exact (show ‖_‖ < _ from this).ne (by rw [norm_mul, norm_mul, x1, mul_one])
theorem det_sub_scalar_one_add_mul_ne_zero {a : Matrix n n ℂ_[p]} {u x : ℂ_[p]} (h : ∀ k l, ‖(a - 1) k l‖ < ‖u‖) (x1 : ‖x‖ = 1) : (a - scalar n (1 + u * x)).det ≠ 0 := fun e => by
  obtain ⟨y, o, w⟩ := exists_mulVec_eq_zero_iff.2 e
  exact o (funext fun k => norm_le_zero_iff.1 (norm_le_of_norm_sub_scalar_mulVec_le h x1 le_rfl (by rw [w]; simp) k))
variable (n) in
def onesColumnIdentity (A : Type) [Zero A] [One A] : Matrix n (Option n) A := of fun k j => j.elim 1 fun l => if k = l then 1 else 0
theorem exists_scalar_near_of_almost_commute {x : Option n → ℂ_[p]} (x1 : ∀ j, ‖x j‖ = 1) (x2 : ∀ j l, j ≠ l → ‖x j - x l‖ = 1) {E E' : Matrix n n ℂ_[p]} (e : ∀ k l, ‖E k l‖ < 1) (e' : ∀ k l, ‖E' k l‖ < 1)
    {Z Y Y' : Matrix (n ⊕ Option n) (n ⊕ Option n) ℂ_[p]} (z : ∀ k l, ‖Z k l‖ ≤ 1) (y : Y = fromBlocks E 0 0 (diagonal x)) (y' : Y' = fromBlocks E' (onesColumnIdentity n _) 0 0)
    (h : ∀ k l, ‖(Z * Y - Y * Z) k l‖ < 1) (h' : ∀ k l, ‖(Z * Y' - Y' * Z) k l‖ < 1) : ∃ s : ℂ_[p], ∀ k l, ‖Z k l - scalar _ s k l‖ < 1 := by
  subst y y'
  let π := QuotientAddGroup.mk' (openBallAddSubgroup p one_pos)
  have q : ∀ y, ‖y‖ < 1 ↔ π y = 0 := fun y => (QuotientAddGroup.eq_zero_iff (N := openBallAddSubgroup p one_pos) y).symm
  have a : ∀ {y}, ‖y‖ < 1 → ∀ k l, π (y * Z k l) = 0 ∧ π (Z k l * y) = 0 := fun u k l => by
    rw [mul_comm, and_self, ← q, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (z k l) (norm_nonneg _) u
  have b : ∀ {y w}, ‖y‖ = 1 → π (w * y) = 0 → π w = 0 := fun u v => by rwa [← q, norm_mul, u, mul_one, q] at v
  simp only [q] at h h' ⊢
  have c1 : ∀ k l, π (Z (.inl k) (.inr l)) = 0 := fun k l => b (x1 l) (by simpa [mul_apply, diagonal_apply, a (e _ _)] using h (.inl k) (.inr l))
  have c2 : ∀ k l, π (Z (.inr k) (.inl l)) = 0 := fun k l => b (x1 k) (by simpa [mul_apply, diagonal_apply, a (e _ _), mul_comm (x k)] using h (.inr k) (.inl l))
  have c3 : ∀ k l, l ≠ k → π (Z (.inr k) (.inr l)) = 0 := fun k l u => b (x2 l k u) (by simpa [mul_apply, diagonal_apply, mul_comm (x k), mul_sub] using h (.inr k) (.inr l))
  have c4 : ∀ k l, π (Z (.inl k) (.inl l)) = π (Z (.inr (some k)) (.inr (some l))) := fun k l => by
    simpa [mul_apply, onesColumnIdentity, a (e' _ _), c3, sub_eq_zero] using h' (.inl k) (.inr (some l))
  have c5 : ∀ k, π (Z (.inr k) (.inr k)) = π (Z (.inr none) (.inr none)) := by
    rintro (_ | k)
    · rfl
    rw [← Finset.sum_eq_single (s := Finset.univ) (f := fun l => π (Z (.inr (some k)) (.inr (some l)))) k (fun l _ u => c3 _ _ (by simpa)) (by simp)]
    simpa [mul_apply, onesColumnIdentity, a (e' _ _), c3, c4, sub_eq_zero] using h' (.inl k) (.inr none)
  refine ⟨Z (.inr none) (.inr none), fun k l => ?_⟩
  obtain rfl | u := eq_or_ne l k
  · rcases l with l | l <;> simp [c4, c5]
  rw [scalar_apply, diagonal_apply_ne' _ u, sub_zero]
  rcases k with k | k <;> rcases l with l | l
  exacts [(c4 _ _).trans (c3 _ _ (by simpa using u)), c1 _ _, c2 _ _, c3 _ _ (by simpa using u)]
end ProPGrothendieck.SurfaceGroupOuterActions.B
