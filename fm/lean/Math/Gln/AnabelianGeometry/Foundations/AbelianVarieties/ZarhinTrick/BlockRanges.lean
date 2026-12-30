import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTrick.EightfoldBlocks

noncomputable section

open Classical

namespace PadicSections.G.ZarhinTrickSubspace

open Matrix PadicSections.G.BlockMatrixPairing PadicSections.G.EightfoldBlockMatrices

variable {F : Type} [Field F] {n : Type} [Fintype n]

def q : Fin 4 → Bool × Bool := ![(false, false), (true, false), (false, true), (true, true)]

def eF (x : N8 n → F) : (Fin 4 → n → F) × (Fin 4 → n → F) :=
  (fun i => (pr (q i).1 (q i).2 false : Matrix n (N8 n) F) *ᵥ x,
    fun i => (pr (q i).1 (q i).2 true : Matrix n (N8 n) F) *ᵥ x)

def eL : (N8 n → F) →ₗ[F] (Fin 4 → n → F) × (Fin 4 → n → F) where
  toFun := eF
  map_add' x y := by
    ext i r <;> simp [eF, Matrix.mulVec_add]
  map_smul' c x := by
    ext i r <;> simp [eF, Matrix.mulVec_smul]

theorem blockLinearMap_apply (x : N8 n → F) : (eL : (N8 n → F) →ₗ[F] _) x = eF x := rfl

def eInv (z : (Fin 4 → n → F) × (Fin 4 → n → F)) : N8 n → F :=
  ∑ i : Fin 4, ((inc (q i).1 (q i).2 false : Matrix (N8 n) n F) *ᵥ z.1 i +
    (inc (q i).1 (q i).2 true : Matrix (N8 n) n F) *ᵥ z.2 i)

theorem e_eInv (z : (Fin 4 → n → F) × (Fin 4 → n → F)) : eF (eInv z) = z := by
  simp only [eF, eInv, Fin.sum_univ_four, Matrix.mulVec_add, eightfoldProj_mulVec_eightfoldIncl_mulVec]
  ext i r <;> fin_cases i <;> simp [q]

theorem sum_dotProduct_eq_dotProduct_eightfoldBlock (A : Matrix n n F) (x y : N8 n → F) :
    ∑ i : Fin 4, ((eF x).1 i ⬝ᵥ (A *ᵥ (eF y).1 i) + (eF x).2 i ⬝ᵥ (A *ᵥ (eF y).2 i)) =
      x ⬝ᵥ (eightfoldBlock A *ᵥ y) := by
  rw [dotProduct_eightfoldBlock_mulVec]
  simp only [eF, Fin.sum_univ_four, Fintype.sum_bool, q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  abel

theorem e_blk (g : Matrix n n F) (x : N8 n → F) :
    eF (eightfoldBlock g *ᵥ x) = (fun i => g *ᵥ (eF x).1 i, fun i => g *ᵥ (eF x).2 i) := by
  simp only [eF, eightfoldProj_mulVec_eightfoldBlock_mulVec]

def BlockProjectionDifference (c : Fin 4 → F) : Matrix n (N8 n) F :=
  pr (q 0).1 (q 0).2 false - ∑ a : Fin 4, c a • (pr (q a).1 (q a).2 true : Matrix n (N8 n) F)

theorem blockProjectionDifference_mulVec (c : Fin 4 → F) (y : N8 n → F) :
    (BlockProjectionDifference c : Matrix n (N8 n) F) *ᵥ y = (eF y).1 0 - ∑ a : Fin 4, c a • (eF y).2 a := by
  simp only [BlockProjectionDifference, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, eF]

theorem range_sup (M : Matrix n (N8 n) F) :
    (⨆ b : Bool × Bool × Bool, LinearMap.range (M * (inc b.1 b.2.1 b.2.2 : Matrix (N8 n) n F)).mulVecLin) =
      LinearMap.range M.mulVecLin := by
  apply le_antisymm
  · exact iSup_le fun b => by rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, ← split8 x]
    simp only [Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun b3 _ => Submodule.sum_mem _ fun b2 _ => Submodule.sum_mem _ fun b1 _ => ?_
    refine Submodule.mem_iSup_of_mem (b1, b2, b3) ⟨(pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ x, ?_⟩
    rw [Matrix.mulVecLin_apply]
    exact (Matrix.mulVec_mulVec _ _ _).symm

end PadicSections.G.ZarhinTrickSubspace
