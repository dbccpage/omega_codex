import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Rotation.Main
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.Degree
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.PairDegree

open Gaussian Discrete Discrete.PartitionProfile Products Matrix ValuedModule
open Fintype (card)
open scoped NNReal Kronecker

noncomputable section

namespace ExactProducts

variable {O ε n κ ρ' κ' : Type} [CommRing O] [Fintype ε] [Fintype n] [Fintype κ] [Fintype ρ']
  [Fintype κ'] {f : LabelledMatrixFun O (PartitionProfile × ℝ)} {k : Matrix ε κ O}
  {out : Matrix n κ O}

open Label in
theorem apply_twistRows_one [inst : DecidableEq κ'] (hf : IsConvexDegree f)
    (h : (fromRows k out).mulVec.Surjective) (p q) :
    f (twistRows k out (1 : Matrix κ' κ' O)) (joinLabels p q) =
      card κ' * f (fromRows k out) p + (card ε + card n) * ∑ i, (q i).2 := by
  have eq : twistRows k out (1 : Matrix κ' κ' O) = (fromRows k out ⊗ₖ (1 : Matrix κ' κ' O)).submatrix
      (Equiv.sumProdDistrib ε n κ').symm (Equiv.refl _) := by
    obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    ext (⟨i, j⟩ | ⟨i, j⟩) c <;> rfl
  have := vol_reindex hf.toIsLogVolume
    (surjective_kronecker h (w := (1 : Matrix κ' κ' O)) fun y => ⟨y, one_mulVec y⟩)
    (Equiv.sumProdDistrib ε n κ').symm (Equiv.refl _) (joinLabels p q)
  rw [eq]
  refine this.trans ?_
  rw [apply_kronecker_one hf h, Fintype.card_sum, Nat.cast_add]

theorem isConvexDegree_twistDegree [Nonempty n] (hf : IsConvexDegree f)
    (tail : ∀ g a, pairDegree f (frame g a) 0 ≤ laplace a)
    (h : (fromRows k out).mulVec.Surjective) (p) : IsConvexDegree (twistDegree f k out p) where
  toIsLogVolume := isLogVolume_twistDegree hf h p
  one q := by
    have ne : (card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [twistDegree, apply_twistRows_one hf h]
    field_simp
    ring
  invariant g _ _ _ _ v hv q := by
    have eq : f (twistRows k out v) (joinLabels p (Prod.map (g • ·) id ∘ q)) =
        f (twistRows k out v) (joinLabels p q) := by
      have := join_smul_of_tail hf tail (surjective_twistRows h hv) 1 g (fun c => (p c.1).1)
        (fun c => (q c.2).1) fun c => (p c.1).2 + (q c.2).2
      simp only [one_smul] at this
      exact this
    simp only [twistDegree, eq]
    rfl
  convexOn {ρ₁ κ₁} _ _ {v} hv g := by
    obtain ⟨g₀, a₀, rfl⟩ := exists_frames p
    choose m hm using exists_labelJoin_frame
    let A (b : κ₁ → (Site →₀ ℝ) × ℝ) (c : κ × κ₁) := joinCoords (a₀ c.1, b c.2)
    have labels (b) : joinLabels (frames g₀ a₀) (frames g b) =
        frames (fun c => m (g₀ c.1) (g c.2)) (A b) := funext fun c => hm ..
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    have affine : s • A x + t • A y = A (s • x + t • y) := by
      funext c
      simp only [A, Pi.add_apply, Pi.smul_apply, ← map_smul, ← map_add]
      exact congrArg _ (Prod.ext (Convex.combo_self hst _) rfl)
    have le := (hf.convexOn (surjective_twistRows h hv) fun c => m (g₀ c.1) (g c.2)).2
      (Set.mem_univ (A x)) (Set.mem_univ (A y)) hs ht hst
    have heights : ∑ i, (frames g (s • x + t • y) i).2 =
        s * ∑ i, (frames g x i).2 + t * ∑ i, (frames g y i).2 := by
      simp [frame, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [affine, smul_eq_mul] at le
    simp only [twistDegree, labels, smul_eq_mul]
    rw [heights, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain rfl : t = 1 - s := by linarith
    linarith

omit [Fintype ε] in
private theorem selectionMatrix_mulVec_eq_comp (s : ε → κ) (x : κ → O) :
    selectionMatrix O s *ᵥ x = x ∘ s := by
  classical
  ext i
  simp [selectionMatrix, mulVec, dotProduct]

open Label in
theorem apply_twistRows_smul_le (hf : IsConvexDegree f) (h : (fromRows k out).mulVec.Surjective) (p)
    {a : O} {e : ℝ} (order : HasOrderGE f a e) :
    f (twistRows k out (a • 1 : Matrix Unit Unit O).bordered)
      (joinLabels p (Sum.elim 0 fun _ => (0, -e))) ≤
      f k p + f (fromRows k out) p - (card ε + card n) * e := by
  have hk := surjective_of_fromRows_left h
  let p' (i : κ) := labelJoin (p i) 0
  let s : κ ⊕ κ ⊕ κ → κ × (Unit ⊕ Unit) :=
    Sum.elim (·, .inl ()) (Sum.elim (·, .inl ()) (·, .inr ()))
  let R := fromRows k out
  let D := fromBlocks k 0 0 (fromCols (a • R) R)
  have onto : (fromCols (a • R) R).mulVec.Surjective := fun y =>
    (h y).elim fun x hx => ⟨Sum.elim 0 x, by simpa [R] using hx⟩
  have select (x : κ × (Unit ⊕ Unit) → O) : selectionMatrix O s *ᵥ x =
      Sum.elim (fun i => x (i, .inl ()))
        (Sum.elim (fun i => x (i, .inl ())) fun i => x (i, .inr ())) := by
    rw [selectionMatrix_mulVec_eq_comp]
    ext (i | i | i) <;> rfl
  have apply_D (x : κ × (Unit ⊕ Unit) → O) : D *ᵥ selectionMatrix O s *ᵥ x =
      Sum.elim (k *ᵥ fun i => x (i, .inl ()))
        (a • (R *ᵥ fun i => x (i, .inl ())) + R *ᵥ fun i => x (i, .inr ())) := by
    rw [select]
    simp [D, fromBlocks_mulVec, smul_mulVec]
  have apply_rows (x : κ × (Unit ⊕ Unit) → O) :
      twistRows k out (a • 1 : Matrix Unit Unit O).bordered *ᵥ x =
        Sum.elim (fun c => (k *ᵥ fun i => x (i, c.2)) c.1) fun c =>
          a * (out *ᵥ fun i => x (i, .inl ())) c.1 + (out *ᵥ fun i => x (i, .inr ())) c.1 := by
    ext (⟨i, j | j⟩ | ⟨i, j⟩) <;>
      simp [twistRows, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum,
        Finset.sum_add_distrib, mul_left_comm, mul_assoc]
  have labels (i) : joinLabels p (Sum.elim 0 fun _ => (0, -e)) (s i) =
      Sum.elim p' (Sum.elim p' fun i => ((p' i).1, (p' i).2 - e)) i := by
    rcases i with i | i | i <;> simp [joinLabels, labelJoin, p', s, sub_eq_add_neg]
  calc _ ≤ f D (Sum.elim p' (Sum.elim p' fun i => ((p' i).1, (p' i).2 - e))) := by
        refine hf.vol_le_of_ker_mul_le_ker (selectionMatrix O s) ?_ ?_
          (surjective_twistRows h (bordered_mulVec_surjective _)) ?_
        · intro i j ne
          obtain rfl : j = s i := by
            by_contra hne
            simp [selectionMatrix, hne] at ne
          exact (labels i).le
        · intro y
          obtain ⟨x₁, h₁⟩ := hk (y ∘ .inl)
          obtain ⟨x₂, h₂⟩ := h (y ∘ .inr - a • (R *ᵥ x₁))
          refine ⟨fun c => Sum.elim (fun _ => x₁ c.1) (fun _ => x₂ c.1) c.2, ?_⟩
          rw [← mulVec_mulVec, apply_D]
          change Sum.elim (k *ᵥ x₁) (a • (R *ᵥ x₁) + fromRows k out *ᵥ x₂) = y
          rw [h₁, h₂, add_sub_cancel, Sum.elim_comp_inl_inr]
        · intro x hx
          rw [apply_D] at hx
          have h₁ (i) : (k *ᵥ fun i => x (i, .inl ())) i = 0 := congrFun hx (.inl i)
          have h₂ (i) : a * (k *ᵥ fun i => x (i, .inl ())) i +
            (k *ᵥ fun i => x (i, .inr ())) i = 0 := congrFun hx (.inr (.inl i))
          have h₃ (i) : a * (out *ᵥ fun i => x (i, .inl ())) i +
            (out *ᵥ fun i => x (i, .inr ())) i = 0 := congrFun hx (.inr (.inr i))
          rw [apply_rows]
          ext (⟨i, j | j⟩ | ⟨i, j⟩)
          · exact h₁ i
          · simpa [h₁] using h₂ i
          · exact h₃ i
    _ = f k p' + f (fromCols (a • R) R) (Sum.elim p' fun i => ((p' i).1, (p' i).2 - e)) :=
        hf.fromBlocks_eq _ _ hk onto
    _ ≤ _ := by
        have le := fromCols_smul_le hf order h p'
        have e₁ : f k p' = f k p := by simpa using apply_labelJoin_const hf hk p 0
        have e₂ : f (fromRows k out) p' = f (fromRows k out) p := by
          simpa using apply_labelJoin_const hf h p 0
        rw [e₂, Fintype.card_sum, Nat.cast_add] at le
        linarith

open Label in
theorem hasOrderGE_twistDegree (hf : IsConvexDegree f) (h : (fromRows k out).mulVec.Surjective) (p)
    {a : O} {e : ℝ} (order : HasOrderGE f a e) : HasOrderGE (twistDegree f k out p) a e := by
  refine le_antisymm ?_
    (vol_le_fromCols (isLogVolume_twistDegree hf h p) _ (fun y => ⟨y, one_mulVec y⟩) _ _)
  have le := apply_twistRows_smul_le hf h p order
  simp only [twistDegree, apply_twistRows_one hf h]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Prod.snd_zero]
  push_cast
  linarith

end ExactProducts
