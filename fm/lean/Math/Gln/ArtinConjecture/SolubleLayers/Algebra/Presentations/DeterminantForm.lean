import Mathlib

namespace ArtinSoluble.DetForm
open Matrix

variable {R n n' ι m k : Type} [CommRing R] [Fintype n] [Fintype n'] [Fintype ι] [Fintype m]
  [DecidableEq n] [DecidableEq n'] [DecidableEq ι] {N : Type} [AddCommGroup N] [Module R N]

def act (A : Matrix k m R) : (m → N) →ₗ[R] k → N where
  toFun x i := ∑ j, A i j • x j
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.smul_sum, smul_comm a]

theorem act_apply (A : Matrix k m R) (x : m → N) (i) : act A x i = ∑ j, A i j • x j := rfl

omit [DecidableEq n] in
theorem act_mul (A : Matrix k n R) (B : Matrix n m R) (x : m → N) : act (A * B) x = act A (act B x) := by
  ext i; simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

theorem act_sub (A B : Matrix k m R) (x : m → N) : act (A - B) x = act A x - act B x := by
  ext; simp [act_apply, sub_smul]

theorem act_add (A B : Matrix k m R) (x : m → N) : act (A + B) x = act A x + act B x := by
  ext; simp [act_apply, add_smul, Finset.sum_add_distrib]

@[simp] theorem act_one (x : n → N) : act (1 : Matrix n n R) x = x := by
  ext; simp [act_apply, Matrix.one_apply]

theorem act_self (A : Matrix k m R) (x : m → R) : act A x = A *ᵥ x := rfl

abbrev RowCokernel (B : Matrix k m R) : Type := (m → R) ⧸ Submodule.span R (Set.range B.row)

def univ [DecidableEq m] (B : Matrix k m R) (j : m) : RowCokernel B := Submodule.Quotient.mk (Pi.single j 1)

theorem act_univ [DecidableEq m] {k' : Type} (B : Matrix k m R) (A : Matrix k' m R) (i) :
    act A (univ B) i = Submodule.Quotient.mk (A i) := by
  simp only [act_apply, univ, ← Submodule.mkQ_apply, ← map_smul, ← map_sum]
  congr 1; ext j; simp [Pi.single_apply]

theorem act_univ_self [DecidableEq m] (B : Matrix k m R) : act B (univ B) = 0 := by
  ext i; rw [act_univ]; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)

omit [DecidableEq n] in
theorem exists_eq_mul [DecidableEq m] {B : Matrix n m R} {A : Matrix k m R} (h : act A (univ B) = 0) :
    ∃ U : Matrix k n R, A = U * B := by
  have := fun i => (Submodule.mem_span_range_iff_exists_fun R).1
    ((Submodule.Quotient.mk_eq_zero _).1 ((act_univ B A i).symm.trans (congrFun h i)))
  choose U hU using this
  exact ⟨Matrix.of U, by ext i j; rw [← hU i]; simp [Matrix.mul_apply]⟩

theorem exists_act_univ [DecidableEq m] {k' : Type} (B : Matrix k m R) (y : k' → RowCokernel B) :
    ∃ P : Matrix k' m R, act P (univ B) = y := by
  choose P hP using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨Matrix.of P, by ext i; rw [act_univ]; exact hP i⟩

theorem det_add_mul (B : Matrix n (n ⊕ ι) R) (g : Matrix ι (n ⊕ ι) R) (K : Matrix ι n R) :
    (fromRows B (K * B + g)).det = (fromRows B g).det := by
  have : fromRows B (K * B + g) = fromBlocks 1 0 K 1 * fromRows B g := by
    simp [fromBlocks_mul_fromRows]
  rw [this, det_mul, det_fromBlocks_zero₁₂]; simp

theorem exists_factor (B : Matrix n (n ⊕ ι) R) (B' : Matrix n' (n' ⊕ ι) R) (P' : Matrix (n' ⊕ ι) (n ⊕ ι) R)
    (P : Matrix (n ⊕ ι) (n' ⊕ ι) R) (U : Matrix n' n R) (H : Matrix (n ⊕ ι) n R) (hU : B' * P' = U * B)
    (hH : H * B + P * P' = 1) : ∃ a : R, ∀ g', (fromRows B' g').det = a * (fromRows B (g' * P')).det := by
  refine ⟨(fromBlocks (fromCols H 0) P (fromBlocks (-U) 0 0 (-1)) (fromRows B' 0)).det, fun g' => ?_⟩
  have h : fromBlocks (fromCols H 0) P (fromBlocks (-U) 0 0 (-1 : Matrix ι ι R)) (fromRows B' 0) *
      fromBlocks (fromRows B 0) (fromRows 0 (-g')) P' 1 = fromBlocks 1 P 0 (fromRows B' g') := by
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simpa [fromCols_mul_fromRows] using hH, by simp [fromCols_mul_fromRows], ?_, ?_⟩ <;>
      ext (i | i) j <;> simp [fromBlocks_mul_fromRows, hU]
  have := congrArg det h
  rw [det_mul, det_fromBlocks_one₂₂, det_fromBlocks_zero₂₁, det_one, one_mul] at this
  rw [← this]; congr 2
  ext (i | i) j <;> simp

theorem exists_factor_of_span (B : Matrix n (n ⊕ ι) R) (B' : Matrix n' (n' ⊕ ι) R) (y : n' ⊕ ι → RowCokernel B)
    (hy : act B' y = 0) (hs : Submodule.span R (Set.range y) = ⊤) :
    ∃ a : R, ∀ g g', act g (univ B) = act g' y → (fromRows B' g').det = a * (fromRows B g).det := by
  have := fun j => (Submodule.mem_span_range_iff_exists_fun R).1 (hs ▸ Submodule.mem_top (x := univ B j))
  choose P hP using this
  obtain ⟨P', rfl⟩ := exists_act_univ B y
  obtain ⟨U, hU⟩ := exists_eq_mul (B := B) (A := B' * P') (by rwa [act_mul])
  obtain ⟨H, hH⟩ := exists_eq_mul (B := B) (A := 1 - Matrix.of P * P') (by
    rw [act_sub, act_one, act_mul, sub_eq_zero]; exact (funext hP).symm)
  obtain ⟨a, ha⟩ := exists_factor B B' P' (Matrix.of P) U H hU (by rw [← hH]; simp)
  refine ⟨a, fun g g' h => ?_⟩
  obtain ⟨K, hK⟩ := exists_eq_mul (B := B) (A := g' * P' - g) (by rw [act_sub, act_mul, h, sub_self])
  rw [ha, ← det_add_mul B g K, ← hK, sub_add_cancel]

theorem exists_unit [IsLocalRing R] {α : Type*} {v w : α → R} (h1 : ∃ a, ∀ i, v i = a * w i)
    (h2 : ∃ b, ∀ i, w i = b * v i) : ∃ u : Rˣ, ∀ i, v i = u * w i := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a * b) with h | h
  · exact ⟨(isUnit_of_mul_isUnit_left h).unit, ha⟩
  · refine ⟨1, fun i => ?_⟩
    have : v i = 0 := h.mul_right_eq_zero.1 (by linear_combination ha i + a * hb i)
    simp [hb, this]

end ArtinSoluble.DetForm
