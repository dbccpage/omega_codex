import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTrick.GaloisMatrixUniqueness

noncomputable section

open Classical

namespace PadicSections.G.EightfoldBlockMatrices

open Matrix PadicSections.G.BlockMatrixPairing

variable {F : Type} [Field F]

section two

variable {m : Type} [Fintype m]

def sel (b : Bool) : Matrix m (m ⊕ m) F := cond b sR sL
def ins (b : Bool) : Matrix (m ⊕ m) m F := cond b iR iL
def bl2 (g : Matrix m m F) : Matrix (m ⊕ m) (m ⊕ m) F := Matrix.fromBlocks g 0 0 g

theorem sel_mulVec_ins_mulVec (b b' : Bool) (w : m → F) :
    (sel b : Matrix m (m ⊕ m) F) *ᵥ ((ins b' : Matrix (m ⊕ m) m F) *ᵥ w) = if b = b' then w else 0 := by
  cases b <;> cases b' <;> simp only [sel, ins, cond_true, cond_false, projLeft_mulVec_inclLeft_mulVec, projLeft_mulVec_inclRight_mulVec, projRight_mulVec_inclLeft_mulVec, projRight_mulVec_inclRight_mulVec] <;> simp

theorem split2 (x : m ⊕ m → F) :
    ∑ b : Bool, (ins b : Matrix (m ⊕ m) m F) *ᵥ ((sel b : Matrix m (m ⊕ m) F) *ᵥ x) = x := by
  rw [Fintype.sum_bool]
  simp only [sel, ins, cond_true, cond_false]
  rw [add_comm]; exact split x

theorem sel_mulVec_bl2_mulVec (b : Bool) (g : Matrix m m F) (x : m ⊕ m → F) :
    (sel b : Matrix m (m ⊕ m) F) *ᵥ (bl2 g *ᵥ x) = g *ᵥ ((sel b : Matrix m (m ⊕ m) F) *ᵥ x) := by
  cases b <;> simp only [sel, bl2, cond_true, cond_false, sL_blk, sR_blk]

theorem dotProduct_doubleBlock_mulVec (A : Matrix m m F) (x y : m ⊕ m → F) :
    x ⬝ᵥ (bl2 A *ᵥ y) = ∑ b : Bool,
      ((sel b : Matrix m (m ⊕ m) F) *ᵥ x) ⬝ᵥ (A *ᵥ ((sel b : Matrix m (m ⊕ m) F) *ᵥ y)) := by
  rw [bl2, dot_blk, Fintype.sum_bool]
  simp only [sel, cond_true, cond_false]
  rw [add_comm]

end two

section eight

variable {n : Type} [Fintype n]

abbrev N8 (n : Type) : Type := ((n ⊕ n) ⊕ (n ⊕ n)) ⊕ ((n ⊕ n) ⊕ (n ⊕ n))

def eightfoldBlock (g : Matrix n n F) : Matrix (N8 n) (N8 n) F := bl2 (bl2 (bl2 g))

def pr (b1 b2 b3 : Bool) : Matrix n (N8 n) F :=
  (sel b1 : Matrix n (n ⊕ n) F) * ((sel b2 : Matrix (n ⊕ n) ((n ⊕ n) ⊕ (n ⊕ n)) F) *
    (sel b3 : Matrix ((n ⊕ n) ⊕ (n ⊕ n)) (N8 n) F))

def inc (b1 b2 b3 : Bool) : Matrix (N8 n) n F :=
  (ins b3 : Matrix (N8 n) ((n ⊕ n) ⊕ (n ⊕ n)) F) * ((ins b2 : Matrix ((n ⊕ n) ⊕ (n ⊕ n)) (n ⊕ n) F) *
    (ins b1 : Matrix (n ⊕ n) n F))

theorem eightfoldProj_mulVec (b1 b2 b3 : Bool) (x : N8 n → F) :
    (pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ x = (sel b1 : Matrix n (n ⊕ n) F) *ᵥ
      ((sel b2 : Matrix (n ⊕ n) ((n ⊕ n) ⊕ (n ⊕ n)) F) *ᵥ
        ((sel b3 : Matrix ((n ⊕ n) ⊕ (n ⊕ n)) (N8 n) F) *ᵥ x)) := by
  simp only [pr, Matrix.mulVec_mulVec]

theorem inc_mulVec (b1 b2 b3 : Bool) (w : n → F) :
    (inc b1 b2 b3 : Matrix (N8 n) n F) *ᵥ w = (ins b3 : Matrix (N8 n) ((n ⊕ n) ⊕ (n ⊕ n)) F) *ᵥ
      ((ins b2 : Matrix ((n ⊕ n) ⊕ (n ⊕ n)) (n ⊕ n) F) *ᵥ ((ins b1 : Matrix (n ⊕ n) n F) *ᵥ w)) := by
  simp only [inc, Matrix.mulVec_mulVec]

theorem eightfoldProj_mulVec_eightfoldIncl_mulVec (b1 b2 b3 c1 c2 c3 : Bool) (w : n → F) :
    (pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ ((inc c1 c2 c3 : Matrix (N8 n) n F) *ᵥ w) =
      if b1 = c1 ∧ b2 = c2 ∧ b3 = c3 then w else 0 := by
  rw [eightfoldProj_mulVec, inc_mulVec, sel_mulVec_ins_mulVec]
  by_cases h3 : b3 = c3
  · rw [if_pos h3, sel_mulVec_ins_mulVec]
    by_cases h2 : b2 = c2
    · rw [if_pos h2, sel_mulVec_ins_mulVec]
      by_cases h1 : b1 = c1
      · rw [if_pos h1, if_pos ⟨h1, h2, h3⟩]
      · rw [if_neg h1, if_neg (fun h => h1 h.1)]
    · rw [if_neg h2, Matrix.mulVec_zero, if_neg (fun h => h2 h.2.1)]
  · rw [if_neg h3, Matrix.mulVec_zero, Matrix.mulVec_zero, if_neg (fun h => h3 h.2.2)]

theorem split8 (x : N8 n → F) :
    ∑ b3 : Bool, ∑ b2 : Bool, ∑ b1 : Bool,
      (inc b1 b2 b3 : Matrix (N8 n) n F) *ᵥ ((pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ x) = x := by
  simp only [inc_mulVec, eightfoldProj_mulVec, ← Matrix.mulVec_sum, split2]

theorem eightfoldProj_mulVec_eightfoldBlock_mulVec (b1 b2 b3 : Bool) (g : Matrix n n F) (x : N8 n → F) :
    (pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ (eightfoldBlock g *ᵥ x) = g *ᵥ ((pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ x) := by
  simp only [eightfoldProj_mulVec, eightfoldBlock, sel_mulVec_bl2_mulVec]

theorem dotProduct_eightfoldBlock_mulVec (A : Matrix n n F) (x y : N8 n → F) :
    x ⬝ᵥ (eightfoldBlock A *ᵥ y) = ∑ b3 : Bool, ∑ b2 : Bool, ∑ b1 : Bool,
      ((pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ x) ⬝ᵥ (A *ᵥ ((pr b1 b2 b3 : Matrix n (N8 n) F) *ᵥ y)) := by
  simp only [eightfoldBlock, dotProduct_doubleBlock_mulVec, eightfoldProj_mulVec]

end eight

end PadicSections.G.EightfoldBlockMatrices
