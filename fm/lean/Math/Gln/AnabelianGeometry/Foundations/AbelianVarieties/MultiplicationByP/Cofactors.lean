import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.Parts.Part04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.QuadraticRelations
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.IntegerCombinations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem regularOn_of_ne_zero_imp {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)
    (L : IntermediateField K Ω) (d d' g : T.M → Ω) (hR : T.IsRationalPeriodicFunction L d g)
    (hd : ∀ X, d' X ≠ 0 → d X ≠ 0) : T.IsRationalPeriodicFunction L d' g :=
  ⟨fun X hX => hR.1 X (hd X hX), fun s X hs hX => hR.2 s X hs (hd _ hX)⟩

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (n N : ℕ)
  (B' : Fin n → T.M) (Bb : Fin N → T.M) (Z : T.M)

def CofactorList : Fin (n + N + 1) → T.M := Fin.append (Fin.append B' Bb) ![Z]

theorem cofactorList_firstBlockIndex (i : Fin n) : CofactorList T n N B' Bb Z (FirstOfThreeBlocksIndex n N i) = B' i := by
  unfold CofactorList FirstOfThreeBlocksIndex; simp [Fin.append_left]

theorem cofactorList_secondBlockIndex (j : Fin N) : CofactorList T n N B' Bb Z (SecondBlockIndex n N j) = Bb j := by
  unfold CofactorList SecondBlockIndex; simp [Fin.append_left, Fin.append_right]

theorem cofactorList_lastBlockIndex : CofactorList T n N B' Bb Z (LastBlockIndex n N) = Z := by
  unfold CofactorList LastBlockIndex; simp [Fin.append_right]

theorem integerCombination_cofactorList_eq_neg (m : ℕ) (hs : m • ∑ i, B' i = ∑ j, Bb j) :
    IntegerCombinationPoint (CofactorList T n N B' Bb Z) (BlockRelationVector n N m) = -Z := by
  unfold BlockRelationVector BlockBasisVector
  rw [integerCombinationPoint_add, integerCombinationPoint_sub, integerCombinationPoint_neg, integerCombinationPoint_smul, integerCombinationPoint_sum, integerCombinationPoint_sum]
  simp only [integerCombinationPoint_single, cofactorList_firstBlockIndex, cofactorList_secondBlockIndex, cofactorList_lastBlockIndex]
  rw [← hs, natCast_zsmul]
  abel

theorem intLinearCombination_cofactorList (m : ℕ) (hs : m • ∑ i, B' i = ∑ j, Bb j) (X : T.M) :
    (∀ i, T.intLinearCombination (KeyIntegerVector n N m (Sum.inl i)) (Fin.cons X (CofactorList T n N B' Bb Z)) =
      m • X + B' i) ∧
    (∀ j, T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inl j))) (Fin.cons X (CofactorList T n N B' Bb Z)) =
      X + Bb j) ∧
    T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inr 0))) (Fin.cons X (CofactorList T n N B' Bb Z)) =
      X + Z ∧
    T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inr 1))) (Fin.cons X (CofactorList T n N B' Bb Z)) =
      -(X + Z) ∧
    T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inr 2))) (Fin.cons X (CofactorList T n N B' Bb Z)) =
      -(X + Z) := by
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · simp only [KeyIntegerVector]; rw [intLinearCombination_cons_cons]
    unfold BlockBasisVector; rw [integerCombinationPoint_single, cofactorList_firstBlockIndex, natCast_zsmul]
  · simp only [KeyIntegerVector]; rw [intLinearCombination_cons_cons]
    unfold BlockBasisVector; rw [integerCombinationPoint_single, cofactorList_secondBlockIndex, one_smul]
  · simp only [KeyIntegerVector, Matrix.cons_val_zero]; rw [intLinearCombination_cons_cons]
    unfold BlockBasisVector; rw [integerCombinationPoint_single, cofactorList_lastBlockIndex, one_smul]
  · simp only [KeyIntegerVector, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [intLinearCombination_cons_cons]
    unfold BlockBasisVector; rw [integerCombinationPoint_neg, integerCombinationPoint_single, cofactorList_lastBlockIndex, neg_one_smul]; abel
  · simp only [KeyIntegerVector, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [intLinearCombination_cons_cons, integerCombination_cofactorList_eq_neg T n N B' Bb Z m hs, neg_one_smul]; abel

end

end PadicSections.G.Mv
