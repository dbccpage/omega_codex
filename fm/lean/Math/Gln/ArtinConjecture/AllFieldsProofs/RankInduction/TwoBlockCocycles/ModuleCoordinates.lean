import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.BlockConjugation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ}

def MemCutInterval (C : Cut n) (i : Fin (n + 1)) : Prop := C.c ≤ i.1 ∧ i.1 ≤ C.c + C.k

variable (C : Cut n) (R : Type) [CommRing R]
open Classical in
def hMod' : Submodule R (MatrixVectorAlgebra n R × R) where
  carrier := {q | (∀ i l, MemCutInterval C i → MemCutInterval C l → q.1.y i l = 0) ∧
    (∀ i l, ¬ MemCutInterval C i → ¬ MemCutInterval C l → q.1.y i l = if i = l then q.2 else 0) ∧ ∀ j : Fin n, j.1 ≠ C.edge → q.1.u j = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun i l _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun i l hi hl => by simp [ha.1 i l hi hl, hb.1 i l hi hl],
    fun i l hi hl => by simp only [Prod.fst_add, MatrixVectorAlgebra.add_y, Matrix.add_apply, ha.2.1 i l hi hl, hb.2.1 i l hi hl, Prod.snd_add]; split_ifs <;> simp,
    fun j hj => by simp [ha.2.2 j hj, hb.2.2 j hj]⟩
  smul_mem' := fun r {a} ha => ⟨fun i l hi hl => by simp [ha.1 i l hi hl],
    fun i l hi hl => by simp only [Prod.smul_fst, MatrixVectorAlgebra.smul_y, Matrix.smul_apply, ha.2.1 i l hi hl, Prod.smul_snd]; split_ifs <;> simp,
    fun j hj => by simp [ha.2.2 j hj]⟩

variable {C R}

theorem edge_lt (C : Cut n) : C.edge < n := by
  have := C.sum; unfold Cut.edge; cases C.first <;> simp <;> omega

theorem inCutBlock_iff (C : Cut n) (i : Fin (n + 1)) : MemCutInterval C i ↔ (i.1 ≤ C.edge ↔ C.first = true) := by
  have := C.sum; have := i.2
  unfold MemCutInterval Cut.c Cut.edge
  cases C.first <;> simp <;> omega

def j0 (C : Cut n) : Fin n := ⟨C.edge, edge_lt C⟩
def εT (C : Cut n) : Mat n R := if C.first then εH C.edge else 1 - εH C.edge
def sg (C : Cut n) : R := if C.first then 1 else -1
variable (C R) in
def uT : MatrixVectorAlgebra n R × R := (MatrixVectorAlgebra.mk (εT C) 0, 1)
variable (C R) in
def edgeElement : MatrixVectorAlgebra n R × R := (MatrixVectorAlgebra.mk 0 (Pi.single (j0 C) 1), 0)
def ofX (Y : Mat n R) : MatrixVectorAlgebra n R × R := (MatrixVectorAlgebra.mk Y 0, 0)

theorem εT_apply (i l : Fin (n + 1)) :
    (εT C : Mat n R) i l = if i = l ∧ ¬ (i.1 ≤ C.edge ↔ C.first = true) then 1 else 0 := by
  unfold εT εH
  by_cases h : i = l
  · subst h
    rcases Nat.lt_or_ge C.edge i.1 with hi | hi
    · have : ¬ i.1 ≤ C.edge := by omega
      cases hf : C.first <;> simp [hi, this, diagonal_apply, Matrix.sub_apply]
    · have : ¬ C.edge < i.1 := by omega
      cases hf : C.first <;> simp [hi, this, diagonal_apply, Matrix.sub_apply]
  · cases hf : C.first <;> simp [h, hf, diagonal_apply, Matrix.sub_apply, one_apply]
theorem εT_apply' (i l : Fin (n + 1)) [Decidable (MemCutInterval C i)] :
    (εT C : Mat n R) i l = if i = l ∧ ¬ MemCutInterval C i then 1 else 0 := by
  rw [εT_apply]; simp only [inCutBlock_iff]

theorem uT_mem_hMod : uT C R ∈ hMod' C R := by
  refine ⟨fun i l hi _ => ?_, fun i l hi hl => ?_, fun j _ => rfl⟩
  · rw [inCutBlock_iff] at hi; simp [uT, εT_apply, hi]
  · rw [inCutBlock_iff] at hi
    simp only [uT, MatrixVectorAlgebra.mk_y, εT_apply]
    by_cases h : i = l
    · subst h; simp [hi]
    · simp [h]
theorem edgeCentral_mem_hMod : edgeElement C R ∈ hMod' C R := by
  refine ⟨fun i l _ _ => rfl, fun i l _ _ => by simp [edgeElement], fun j hj => ?_⟩
  simp only [edgeElement, MatrixVectorAlgebra.mk_u]
  rw [Pi.single_apply, if_neg (fun h => hj (by rw [h]; rfl))]
theorem ofX_mem_of_isUpperOffBlock {Y : Mat n R} (hY : IsUpperOffBlock C.edge Y) : ofX Y ∈ hMod' C R := by
  refine ⟨fun i l hi hl => hY i l ?_, fun i l hi hl => ?_, fun j _ => rfl⟩
  · rw [inCutBlock_iff] at hi hl; by_cases hf : C.first = true <;> simp_all <;> omega
  · rw [inCutBlock_iff] at hi hl
    simp only [ofX, MatrixVectorAlgebra.mk_y]
    rw [hY i l (by by_cases hf : C.first = true <;> simp_all <;> omega)]
    split_ifs <;> rfl
theorem ofX_mem_of_isLowerOffBlock {Y : Mat n R} (hY : IsLowerOffBlock C.edge Y) : ofX Y ∈ hMod' C R := by
  refine ⟨fun i l hi hl => hY i l ?_, fun i l hi hl => ?_, fun j _ => rfl⟩
  · rw [inCutBlock_iff] at hi hl; by_cases hf : C.first = true <;> simp_all <;> omega
  · rw [inCutBlock_iff] at hi hl
    simp only [ofX, MatrixVectorAlgebra.mk_y]
    rw [hY i l (by by_cases hf : C.first = true <;> simp_all <;> omega)]
    split_ifs <;> rfl

theorem decomp {a : MatrixVectorAlgebra n R × R} (ha : a ∈ hMod' C R) :
    a = a.2 • uT C R + ofX (upperOffBlockPart C.edge a.1.y) + ofX (lowerOffBlockPart C.edge a.1.y) + a.1.u (j0 C) • edgeElement C R := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine Prod.ext (MatrixVectorAlgebra.ext ?_ fun j => ?_) (by simp [uT, ofX, edgeElement])
  · ext i l
    simp only [uT, ofX, edgeElement, Prod.fst_add, Prod.smul_fst, MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.smul_y, MatrixVectorAlgebra.mk_y, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, εT_apply, upperOffBlockPart, lowerOffBlockPart, of_apply, Matrix.zero_apply, mul_zero, add_zero]
    by_cases hP : i.1 ≤ C.edge ∧ C.edge < l.1
    · have : ¬ (C.edge < i.1 ∧ l.1 ≤ C.edge) := by omega
      have : ¬ (i = l) := fun h => by subst h; omega
      simp_all
    by_cases hM : C.edge < i.1 ∧ l.1 ≤ C.edge
    · have : ¬ (i = l) := fun h => by subst h; omega
      simp_all
    simp only [hP, hM, if_false, add_zero]
    have hil : (i.1 ≤ C.edge ↔ l.1 ≤ C.edge) := ⟨fun h => by omega, fun h => by omega⟩
    have hsame : (MemCutInterval C i ↔ MemCutInterval C l) := by rw [inCutBlock_iff, inCutBlock_iff, hil]
    by_cases hi : MemCutInterval C i
    · rw [h1 i l hi (hsame.1 hi)]; rw [inCutBlock_iff] at hi; simp [hi]
    · rw [h2 i l hi (fun h => hi (hsame.2 h))]
      rw [inCutBlock_iff] at hi
      by_cases h : i = l
      · subst h; simp [hi]
      · simp [h]
  · simp only [uT, ofX, edgeElement, Prod.fst_add, Prod.smul_fst, MatrixVectorAlgebra.add_u, MatrixVectorAlgebra.smul_u, MatrixVectorAlgebra.mk_u, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, mul_zero, zero_add]
    by_cases hj : j = j0 C
    · subst hj; simp
    · rw [h3 j (fun h => hj (Fin.ext h)), Pi.single_apply, if_neg hj, mul_zero]

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
