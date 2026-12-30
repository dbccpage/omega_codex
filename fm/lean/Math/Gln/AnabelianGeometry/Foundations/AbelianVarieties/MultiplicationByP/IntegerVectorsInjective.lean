import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

section
variable (n N : ℕ)

def FirstOfThreeBlocksIndex (i : Fin n) : Fin (n + N + 1) := Fin.castAdd 1 (Fin.castAdd N i)
def SecondBlockIndex (j : Fin N) : Fin (n + N + 1) := Fin.castAdd 1 (Fin.natAdd n j)
def LastBlockIndex : Fin (n + N + 1) := Fin.natAdd (n + N) (0 : Fin 1)

theorem firstBlockIndex_val (i : Fin n) : (FirstOfThreeBlocksIndex n N i).val = i.val := rfl
theorem secondBlockIndex_val (j : Fin N) : (SecondBlockIndex n N j).val = n + j.val := rfl
theorem lastBlockIndex_val : (LastBlockIndex n N).val = n + N := rfl

def BlockBasisVector (s : Fin (n + N + 1)) : Fin (n + N + 1) → ℤ := Pi.single s 1

theorem blockBasisVector_apply (s t : Fin (n + N + 1)) :
    BlockBasisVector n N s t = if t.val = s.val then 1 else 0 := by
  unfold BlockBasisVector
  rw [Pi.single_apply]
  by_cases h : t = s
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (Fin.ext h')

def BlockRelationVector (m : ℤ) : Fin (n + N + 1) → ℤ :=
  -BlockBasisVector n N (LastBlockIndex n N) - m • ∑ i, BlockBasisVector n N (FirstOfThreeBlocksIndex n N i) +
    ∑ j, BlockBasisVector n N (SecondBlockIndex n N j)

def KeyIntegerVector (m : ℤ) : Fin n ⊕ (Fin N ⊕ Fin 3) → (Fin (n + N + 1 + 1) → ℤ)
  | Sum.inl i => Fin.cons m (BlockBasisVector n N (FirstOfThreeBlocksIndex n N i))
  | Sum.inr (Sum.inl j) => Fin.cons 1 (BlockBasisVector n N (SecondBlockIndex n N j))
  | Sum.inr (Sum.inr t) => ![Fin.cons 1 (BlockBasisVector n N (LastBlockIndex n N)),
      Fin.cons (-1) (-BlockBasisVector n N (LastBlockIndex n N)), Fin.cons (-1) (BlockRelationVector n N m)] t

def BlockCoefficientFunction (P : ℤ) : Fin n ⊕ (Fin N ⊕ Fin 3) → ℤ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr t) => ![P, -(P - 1), -1] t

theorem firstBlockIndex_ne_lastBlockIndex (i : Fin n) : FirstOfThreeBlocksIndex n N i ≠ LastBlockIndex n N := by
  intro h; have := congrArg Fin.val h; rw [firstBlockIndex_val, lastBlockIndex_val] at this; omega

theorem secondBlockIndex_ne_firstBlockIndex (i : Fin n) (j : Fin N) : SecondBlockIndex n N j ≠ FirstOfThreeBlocksIndex n N i := by
  intro h; have := congrArg Fin.val h; rw [firstBlockIndex_val, secondBlockIndex_val] at this; omega

theorem firstBlockIndex_inj (i i' : Fin n) : FirstOfThreeBlocksIndex n N i' = FirstOfThreeBlocksIndex n N i ↔ i' = i := by
  constructor
  · intro h; have := congrArg Fin.val h; rw [firstBlockIndex_val, firstBlockIndex_val] at this; exact Fin.ext this
  · rintro rfl; rfl

theorem blockRelationVector_firstBlockIndex (m : ℤ) (i : Fin n) : BlockRelationVector n N m (FirstOfThreeBlocksIndex n N i) = -m := by
  unfold BlockRelationVector BlockBasisVector
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply,
    Pi.single_apply, if_neg (firstBlockIndex_ne_lastBlockIndex n N i).symm]
  have h1 : (∑ c : Fin n, if FirstOfThreeBlocksIndex n N i = FirstOfThreeBlocksIndex n N c then (1:ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb ((firstBlockIndex_inj n N i b).1 h'.symm)
    · simp
  have h2 : (∑ c : Fin N, if FirstOfThreeBlocksIndex n N i = SecondBlockIndex n N c then (1:ℤ) else 0) = 0 :=
    Finset.sum_eq_zero (fun c _ => if_neg (fun h' => secondBlockIndex_ne_firstBlockIndex n N i c h'.symm))
  rw [h1, h2]; simp [firstBlockIndex_ne_lastBlockIndex n N i]

theorem blockBasisVector_last_firstBlockIndex (i : Fin n) : BlockBasisVector n N (LastBlockIndex n N) (FirstOfThreeBlocksIndex n N i) = 0 := by
  unfold BlockBasisVector; rw [Pi.single_apply, if_neg (firstBlockIndex_ne_lastBlockIndex n N i)]

theorem integerVectors_injective (m : ℤ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    Function.Injective (KeyIntegerVector n N m) := by
  intro a b h
  have h0 := congrFun h 0
  rcases a with i | j | t <;> rcases b with i' | j' | t'
  · have h1 := congrFun h (FirstOfThreeBlocksIndex n N i).succ
    simp [KeyIntegerVector, blockBasisVector_apply, firstBlockIndex_val] at h1
    have hv : i.val = i'.val := by by_contra hc; simp [hc] at h1
    exact congrArg _ (Fin.ext hv)
  · simp [KeyIntegerVector] at h0; omega
  · fin_cases t' <;> simp [KeyIntegerVector] at h0 <;> omega
  · simp [KeyIntegerVector] at h0; omega
  · have h1 := congrFun h (SecondBlockIndex n N j).succ
    simp [KeyIntegerVector, blockBasisVector_apply, secondBlockIndex_val] at h1
    exact congrArg _ (congrArg _ (Fin.ext (by omega)))
  · have h1 := congrFun h (LastBlockIndex n N).succ
    fin_cases t' <;> simp [KeyIntegerVector, blockBasisVector_apply, secondBlockIndex_val, lastBlockIndex_val] at h0 h1 <;> omega
  · fin_cases t <;> simp [KeyIntegerVector] at h0 <;> omega
  · have h1 := congrFun h (LastBlockIndex n N).succ
    fin_cases t <;> simp [KeyIntegerVector, blockBasisVector_apply, secondBlockIndex_val, lastBlockIndex_val] at h0 h1 <;> omega
  · have h1 := congrFun h (FirstOfThreeBlocksIndex n N ⟨0, hn⟩).succ
    have hd := blockRelationVector_firstBlockIndex n N m ⟨0, hn⟩
    have he := blockBasisVector_last_firstBlockIndex n N ⟨0, hn⟩
    fin_cases t <;> fin_cases t' <;>
      simp [KeyIntegerVector] at h0 h1 ⊢ <;>
      omega

end

end PadicSections.G.Mv
