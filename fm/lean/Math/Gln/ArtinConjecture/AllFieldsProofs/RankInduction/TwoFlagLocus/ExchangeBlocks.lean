import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Statement
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {k : ℕ} {R : Type} [CommRing R]

def eqv (k : ℕ) : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (k + k + 1 + 1) := finSumFinEquiv.trans (finCongr (by omega))
theorem eqv_inl_val (i : Fin (k + 1)) : (eqv k (.inl i)).1 = i := by simp [eqv]
theorem eqv_inr_val (i : Fin (k + 1)) : (eqv k (.inr i)).1 = k + 1 + i := by simp [eqv, add_comm]
theorem eqv_inl (i : Fin (k + 1)) : eqv k (.inl i) = sh 0 i := Fin.ext (by rw [eqv_inl_val, FlaggedLoci.sh_val i (by omega), zero_add])
theorem eqv_inr (i : Fin (k + 1)) : eqv k (.inr i) = sh (k + 1) i := Fin.ext (by rw [eqv_inr_val, FlaggedLoci.sh_val i (by omega)])

def bl (y : Mat (k + k + 1) R) : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) R := y.submatrix (eqv k) (eqv k)
theorem blockForm_mul (x y : Mat (k + k + 1) R) : bl (x * y) = bl x * bl y := (submatrix_mul_equiv x y _ (eqv k) _).symm
theorem blockForm_inj {x y : Mat (k + k + 1) R} (h : bl x = bl y) : x = y := by
  ext i l
  obtain ⟨i, rfl⟩ := (eqv k).surjective i
  obtain ⟨l, rfl⟩ := (eqv k).surjective l
  exact congrFun₂ h i l

theorem hat_hat (v : WildPrime D.K) (y : Mat (k + k + 1) R) : hat k v (hat k v y) = y := by
  unfold hat; split_ifs <;> simp
theorem hat_diag (v : WildPrime D.K) (y : Mat (k + k + 1) R) (i) : hat k v y i i = y i i := by
  unfold hat; split_ifs <;> simp
theorem hat_tri {v : WildPrime D.K} {y : Mat (k + k + 1) R} : hat k v y ∈ tri _ R true ↔ y ∈ tri _ R (up v.1) := by
  unfold hat
  cases h : up v.1
  · simp only [mem_tri, Out, Bool.false_eq_true, if_false, if_true, transpose_apply]
    exact ⟨fun H i l a => H l i a, fun H i l a => H l i a⟩
  · simp
theorem hat_map {R' : Type} [CommRing R'] (f : R → R') (v : WildPrime D.K) (y : Mat (k + k + 1) R) (i l) :
    hat k v (y.map f) i l = f (hat k v y i l) := by
  unfold hat; split_ifs <;> simp

theorem bl_hat_eq_fromBlocks {v : WildPrime D.K} {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1)) :
    bl (hat k v y) = fromBlocks (upperLeftBlock₃ k v y) (upperRightBlock₆ k v y) 0 (lowerRightBlock₃ k v y) := by
  have h' := hat_tri.2 h
  ext (i | i) (l | l)
  · simp [bl, eqv_inl, upperLeftBlock₃]
  · simp [bl, eqv_inl, eqv_inr, upperRightBlock₆]
  · simp only [bl, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
    exact h' _ _ (by simp only [Out, if_true, Fin.lt_def, eqv_inl_val, eqv_inr_val]; omega)
  · simp [bl, eqv_inr, lowerRightBlock₃]

theorem upperLeftBlock_eq_zero_of_triangular {v : WildPrime D.K} {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1)) {i l} (a : l < i) : upperLeftBlock₃ k v y i l = 0 :=
  hat_tri.2 h _ _ (by simp only [Out, if_true, Fin.lt_def, ← eqv_inl, eqv_inl_val]; omega)
theorem blkV'_tri {v : WildPrime D.K} {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1)) {i l} (a : l < i) : lowerRightBlock₃ k v y i l = 0 :=
  hat_tri.2 h _ _ (by simp only [Out, if_true, Fin.lt_def, ← eqv_inr, eqv_inr_val]; omega)

theorem toMat_up (t : Fin (k + k + 1) → R) {y : Mat (k + k + 1) R} (h : y ∈ tri _ R true) : toMat t y = y := by
  ext i l
  rw [toMat_apply]
  rcases le_or_gt i l with a | a
  · rw [wt_of_le t a, one_mul]
  · rw [h i l (by simpa [Out] using a), mul_zero]

abbrev swapHalves (i : Fin (k + k + 1 + 1)) : Fin (k + k + 1 + 1) := sh ((k + k + 1) / 2 + 1) i
theorem sw_eqv_inl (i : Fin (k + 1)) : swapHalves (eqv k (.inl i)) = eqv k (.inr i) := by
  apply Fin.ext
  have := i.2
  simp only [swapHalves, sh, Fin.val_ofNat, eqv_inl_val, eqv_inr_val, show (k + k + 1) / 2 = k by omega]
  exact Nat.mod_eq_of_lt (by omega)
theorem swapHalves_inr (i : Fin (k + 1)) : swapHalves (eqv k (.inr i)) = eqv k (.inl i) := by
  apply Fin.ext
  have := i.2
  simp only [swapHalves, sh, Fin.val_ofNat, eqv_inl_val, eqv_inr_val, show (k + k + 1) / 2 = k by omega]
  rw [show k + 1 + (k + 1 + (i : ℕ)) = i + (k + k + 1 + 1) by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)
theorem swapHalves_swapHalves (i : Fin (k + k + 1 + 1)) : swapHalves (swapHalves i) = i := by
  obtain ⟨i | i, rfl⟩ := (eqv k).surjective i <;> simp only [sw_eqv_inl, swapHalves_inr]

def flip (v : WildPrime D.K) (y : Mat (k + k + 1) R) : Mat (k + k + 1) R :=
  hat k v ((fromBlocks (lowerRightBlock₃ k v y) (upperRightBlock₆ k v y) 0 (upperLeftBlock₃ k v y)).submatrix (eqv k).symm (eqv k).symm)
theorem bl_hat_flip_eq_fromBlocks (v : WildPrime D.K) (y : Mat (k + k + 1) R) :
    bl (hat k v (flip v y)) = fromBlocks (lowerRightBlock₃ k v y) (upperRightBlock₆ k v y) 0 (upperLeftBlock₃ k v y) := by
  rw [flip, hat_hat, bl, submatrix_submatrix]; simp
theorem flip_tri {v : WildPrime D.K} {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1)) : flip v y ∈ tri _ R (up v.1) := by
  rw [← hat_tri]
  intro i l a
  obtain ⟨i, rfl⟩ := (eqv k).surjective i
  obtain ⟨l, rfl⟩ := (eqv k).surjective l
  refine (congrFun₂ (bl_hat_flip_eq_fromBlocks v y) i l).trans ?_
  simp only [Out, if_true, Fin.lt_def] at a
  rcases i with i | i <;> rcases l with l | l <;> simp only [eqv_inl_val, eqv_inr_val] at a
  · exact blkV'_tri h a
  · omega
  · rfl
  · exact upperLeftBlock_eq_zero_of_triangular h (by rw [Fin.lt_def]; omega)
theorem flip_diag (v : WildPrime D.K) (y : Mat (k + k + 1) R) (i) : flip v y i i = y (swapHalves i) (swapHalves i) := by
  obtain ⟨i, rfl⟩ := (eqv k).surjective i
  rw [← hat_diag v (flip v y), ← hat_diag v y]
  refine (congrFun₂ (bl_hat_flip_eq_fromBlocks v y) i i).trans ?_
  rcases i with i | i
  · rw [sw_eqv_inl, eqv_inr]; rfl
  · rw [swapHalves_inr, eqv_inl]; rfl

section turn
variable (ζ : R) (t : Fin (k + k + 1) → R) {v : WildPrime D.K}

theorem turn_uni (v : WildPrime D.K) : IsUni (!up v.1) (turnMat D ζ t v) := by
  refine ⟨fun i l a => ?_, fun i => ?_⟩
  · have ne : i ≠ l := by rintro rfl; simp [Out] at a
    simp only [turnMat, Matrix.add_apply, Matrix.one_apply_ne ne, zero_add]
    cases h : up v.1 <;> simp only [h, Out, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false, Fin.lt_def] at a ⊢
    all_goals split_ifs
    all_goals first | rfl | (simp only [transpose_apply, of_apply]; exact if_neg (by omega))
  · simp only [turnMat, Matrix.add_apply, Matrix.one_apply_eq]
    split_ifs <;> simp

theorem turn_off (hv : v ∉ DistinguishedWildPrimes D) : turnMat D ζ t v = 1 := by simp [turnMat, hv]

theorem bl_hat_turnMat_eq_fromBlocks (hv : v ∈ DistinguishedWildPrimes D) : bl (toMat t (hat k v (turnMat D ζ t v))) = fromBlocks 1 0 ((ζ * ∏ j, t j) • 1) 1 := by
  have e : hat k v (turnMat D ζ t v) = 1 + .of fun i l : Fin (k + k + 1 + 1) =>
      if i.1 = (k + k + 1) / 2 + 1 + l.1 then ζ * ∏ j : Fin (k + k + 1) with ¬ (l.1 ≤ j.1 ∧ j.1 < i.1), t j else 0 := by
    simp only [hat, turnMat, if_pos hv]; split_ifs <;> simp
  rw [e, show (k + k + 1) / 2 = k by omega]
  ext (i | i) (l | l) <;> have := i.2 <;> have := l.2 <;>
    simp only [bl, submatrix_apply, toMat_apply, Matrix.add_apply, of_apply, eqv_inl_val, eqv_inr_val, one_apply, (eqv k).injective.eq_iff,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, zero_add]
  · rw [if_neg (by omega : ¬ (i.1 = k + 1 + l.1)), add_zero]; split_ifs with h
    · subst h; simp
    · simp
  · rw [if_neg (by omega), mul_zero]
  · by_cases h : i = l
    · subst h
      rw [if_pos rfl, if_pos rfl, mul_one, wt, mul_left_comm, Finset.prod_filter, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [eqv_inl_val, eqv_inr_val]
      split_ifs <;> simp
    · rw [if_neg (fun e => h (Fin.ext (by omega))), if_neg h]; simp
  · rw [if_neg (by omega : ¬ (k + 1 + i.1 = k + 1 + (k + 1 + l.1))), add_zero]; split_ifs with h
    · subst h; simp
    · simp

def Rel (v : WildPrime D.K) (z : R) (y y' : Mat (k + k + 1) R) : Prop :=
  if up v.1 then fromBlocks 1 0 (z • 1) 1 * bl (hat k v y') = bl (hat k v y) * fromBlocks 1 0 (z • 1) 1
  else bl (hat k v y') * fromBlocks 1 0 (z • 1) 1 = fromBlocks 1 0 (z • 1) 1 * bl (hat k v y)

theorem hat_omul_eq_ite (x y : Mat (k + k + 1) R) :
    hat k v (triangularAlgebraMul t x y) = if up v.1 then triangularAlgebraMul t (hat k v x) (hat k v y) else triangularAlgebraMul t (hat k v y) (hat k v x) := by
  unfold hat; split_ifs; exacts [rfl, orderMul_transpose t x y]

theorem rel_iff (hv : v ∈ DistinguishedWildPrimes D) (ht : ∀ j, t j ∈ nonZeroDivisors R) {y y' : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1))
    (h' : y' ∈ tri _ R (up v.1)) :
    triangularAlgebraMul t (turnMat D ζ t v) y' = triangularAlgebraMul t y (turnMat D ζ t v) ↔ Rel v (ζ * ∏ j, t j) y y' := by
  have inj : Function.Injective fun x : Mat (k + k + 1) R => bl (toMat t (hat k v x)) := fun x x' e => by
    have := congrArg (hat k v) (toMat_injective t ht (blockForm_inj e))
    rwa [hat_hat, hat_hat] at this
  rw [← inj.eq_iff, Rel]
  simp only [hat_omul_eq_ite]
  split_ifs <;> rw [toMat_orderMul, toMat_orderMul, blockForm_mul, blockForm_mul, bl_hat_turnMat_eq_fromBlocks ζ t hv, toMat_up t (hat_tri.2 h), toMat_up t (hat_tri.2 h')]

theorem uconj_rel (c : El (k + k + 1) R) :
    triangularAlgebraMul t (turnMat D ζ t v) (unipotentConj t (turnMat D ζ t v) c).y = triangularAlgebraMul t c.y (turnMat D ζ t v) := by
  have e : triangularAlgebraMul t (turnMat D ζ t v) (uinv t (turnMat D ζ t v)) = 1 := congrArg El.y (IsUni.uinv t (turn_uni ζ t v)).2.2
  simp only [unipotentConj, groupMul_y_eq_algebraMul, ← orderMul_assoc, e, one_orderMul]

theorem cancel_left {y y' : Mat (k + k + 1) R} (h : triangularAlgebraMul t (turnMat D ζ t v) y = triangularAlgebraMul t (turnMat D ζ t v) y') : y = y' := by
  have e : triangularAlgebraMul t (uinv t (turnMat D ζ t v)) (turnMat D ζ t v) = 1 := congrArg El.y (IsUni.uinv t (turn_uni ζ t v)).2.1
  rw [← one_orderMul t y, ← e, orderMul_assoc, h, ← orderMul_assoc, e, one_orderMul]
theorem cancel_right {y y' : Mat (k + k + 1) R} (h : triangularAlgebraMul t y (turnMat D ζ t v) = triangularAlgebraMul t y' (turnMat D ζ t v)) : y = y' := by
  have e : triangularAlgebraMul t (turnMat D ζ t v) (uinv t (turnMat D ζ t v)) = 1 := congrArg El.y (IsUni.uinv t (turn_uni ζ t v)).2.2
  rw [← orderMul_one t y, ← e, ← orderMul_assoc, h, orderMul_assoc, e, orderMul_one]

theorem rel_blocks {z : R} (hz : z ∈ nonZeroDivisors R) {y y' : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1))
    (h' : y' ∈ tri _ R (up v.1)) (r : Rel v z y y') :
    lowerRightBlock₃ k v y = upperLeftBlock₃ k v y + (sgn v * z) • upperRightBlock₆ k v y ∧ lowerRightBlock₃ k v y' = upperLeftBlock₃ k v y' + (sgn v * -z) • upperRightBlock₆ k v y' := by
  have can {A B : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (e : z • A = z • B) : A = B := by
    ext i l; exact (mul_cancel_left_mem_nonZeroDivisors hz).1 (congrFun₂ e i l)
  rw [Rel, bl_hat_eq_fromBlocks h, bl_hat_eq_fromBlocks h'] at r
  unfold sgn
  split_ifs at r ⊢ <;> simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul] at r <;> obtain ⟨a, b, c, d⟩ := r
  · replace c := can c
    refine ⟨by rw [← c, a, one_mul], ?_⟩
    rw [c, ← d, one_mul, neg_smul]; abel
  · replace c := can c
    refine ⟨?_, ?_⟩
    · rw [← c, d, neg_mul, one_mul, neg_smul]; abel
    · rw [c, ← a, neg_mul_neg, one_mul]

theorem rel_flip {z : R} {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1))
    (e : lowerRightBlock₃ k v y = upperLeftBlock₃ k v y + (sgn v * z) • upperRightBlock₆ k v y) : Rel v z y (flip v y) := by
  rw [Rel, bl_hat_eq_fromBlocks h, bl_hat_flip_eq_fromBlocks, e]
  unfold sgn
  split_ifs <;> simp [fromBlocks_multiply, add_comm]
theorem rel_flip' {z : R} {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1))
    (e : lowerRightBlock₃ k v y = upperLeftBlock₃ k v y + (sgn v * -z) • upperRightBlock₆ k v y) : Rel v z (flip v y) y := by
  rw [Rel, bl_hat_eq_fromBlocks h, bl_hat_flip_eq_fromBlocks, e]
  unfold sgn
  split_ifs <;> simp [fromBlocks_multiply, add_comm]

variable (hv : v ∈ DistinguishedWildPrimes D) (ht : ∀ j, t j ∈ nonZeroDivisors R) (c : El (k + k + 1) R)
include hv ht
theorem turn_blocks (hζ : ζ ∈ nonZeroDivisors R) (h : c.y ∈ tri _ R (up v.1)) (h' : (unipotentConj t (turnMat D ζ t v) c).y ∈ tri _ R (up v.1)) :
    lowerRightBlock₃ k v c.y = upperLeftBlock₃ k v c.y + (sgn v * (ζ * ∏ j, t j)) • upperRightBlock₆ k v c.y ∧
      lowerRightBlock₃ k v (unipotentConj t (turnMat D ζ t v) c).y = upperLeftBlock₃ k v (unipotentConj t (turnMat D ζ t v) c).y +
        (sgn v * -(ζ * ∏ j, t j)) • upperRightBlock₆ k v (unipotentConj t (turnMat D ζ t v) c).y :=
  rel_blocks (mul_mem hζ (prod_mem fun j _ => ht j)) h h' ((rel_iff ζ t hv ht h h').1 (uconj_rel ζ t c))
theorem turn_eq_flip (h : c.y ∈ tri _ R (up v.1)) (e : lowerRightBlock₃ k v c.y = upperLeftBlock₃ k v c.y + (sgn v * (ζ * ∏ j, t j)) • upperRightBlock₆ k v c.y) :
    (unipotentConj t (turnMat D ζ t v) c).y = flip v c.y :=
  cancel_left ζ t ((uconj_rel ζ t c).trans ((rel_iff ζ t hv ht h (flip_tri h)).2 (rel_flip h e)).symm)
theorem eq_flip_turn (h : (unipotentConj t (turnMat D ζ t v) c).y ∈ tri _ R (up v.1))
    (e : lowerRightBlock₃ k v (unipotentConj t (turnMat D ζ t v) c).y = upperLeftBlock₃ k v (unipotentConj t (turnMat D ζ t v) c).y +
        (sgn v * -(ζ * ∏ j, t j)) • upperRightBlock₆ k v (unipotentConj t (turnMat D ζ t v) c).y) :
    c.y = flip v (unipotentConj t (turnMat D ζ t v) c).y :=
  cancel_right ζ t ((uconj_rel ζ t c).symm.trans ((rel_iff ζ t hv ht (flip_tri h) h).2 (rel_flip' h e)))
end turn

end ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth
