import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnGluing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMove
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS

theorem sum_lt {K : Type} [AddCommMonoid K] {n r : ℕ} (hr : r ≤ n) (f : Fin n → K)
    (hf : ∀ k : Fin n, r ≤ k.val → f k = 0) : ∑ k, f k = ∑ k : Fin r, f (Fin.castLE hr k) := by
  let g : ℕ → K := fun i => if h : i < n then f ⟨i, h⟩ else 0
  have e1 : ∑ k, f k = ∑ k : Fin n, g k := Finset.sum_congr rfl fun k _ => by simp [g, k.2]
  have e2 : ∑ k : Fin r, f (Fin.castLE hr k) = ∑ k : Fin r, g k := Finset.sum_congr rfl fun k _ => by
    simp only [g, show (k : ℕ) < n by omega, dite_true]; rfl
  rw [e1, e2, Fin.sum_univ_eq_sum_range g n, Fin.sum_univ_eq_sum_range g r]
  symm
  apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
  intro i hi hi'
  simp only [Finset.mem_range, not_lt] at hi hi'
  simp [g, hi, hf ⟨i, hi⟩ hi']

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

def nv (n r j : ℕ) (v : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i m =>
  if i = m then 1 else if h : i.val < r ∧ m.val = j then v ⟨i.val, h.1⟩ else 0

def sectionRowEntry (n r j : ℕ) (yk : QL.TYk n r j → Q.x.K) (b : Fin (n - r)) : Q.x.K :=
  if b.val = j - r then 1 else
  if h : j - r < b.val ∧ r ≤ j ∧ 2 * r ≤ n ∧ n ≤ j + r then
    yk ⟨(⟨j - r, by have := b.2; omega⟩, b), by simp only [Fin.lt_def]; omega, by simp only; omega, by simp only; omega⟩
  else 0

def sectionRowTail (n r j : ℕ) (yk : QL.TYk n r j → Q.x.K) (t : Fin (n - (j - 1) - 1)) : Q.x.K :=
  if h : j - r + t.val < n - r then sectionRowEntry Q n r j yk ⟨j - r + t.val, h⟩ else 0

def xv {r j : ℕ} (X : Fin (j - r) × Fin r → Q.x.K) (v : Fin r → Q.x.K) (p : Fin (j - r)) : Q.x.K :=
  ∑ m, X (p, m) * v m

def movedUpperCoords (n r j : ℕ) (v : Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (p : QL.TYd n r j) : Q.x.K :=
  yd p - (if h : p.1.1.val < j - r then xv Q X v ⟨p.1.1.val, h⟩ else 0) * sectionRowEntry Q n r j yk p.1.2

def columnRowProduct (n r j : ℕ) (v : Fin r → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (p : Fin r × Fin (n - (j - 1) - 1)) : Q.x.K :=
  v p.1 * sectionRowTail Q n r j yk p.2

section
variable {n r j : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r)
include h1 h2 h3 h4 h5

theorem splitBlockSectionMatrix_top (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (i m : Fin n) (hi : i.val < r) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i m = if i = m then 1 else 0 := by
  simp only [QS.splitBlockSectionMatrix, of_apply]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff, Fin.val_mk] at *; omega) | omega | (congr 1; apply Subtype.ext; simp only [Prod.mk.injEq, Fin.mk.injEq]; omega)

theorem splitBlockSectionMatrix_left (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (i m : Fin n) (hi : r ≤ i.val) (hm : m.val < r) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i m =
      if h : i.val < j then X (⟨i.val - r, by omega⟩, ⟨m.val, hm⟩) else 0 := by
  simp only [QS.splitBlockSectionMatrix, of_apply]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff, Fin.val_mk] at *; omega) | omega | (congr 1; apply Subtype.ext; simp only [Prod.mk.injEq, Fin.mk.injEq]; omega)

theorem splitBlockSectionMatrix_row (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (m : Fin n) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) ⟨j, h4⟩ m =
      if h : r ≤ m.val then sectionRowEntry Q n r j yk ⟨m.val - r, by omega⟩ else 0 := by
  simp only [QS.splitBlockSectionMatrix, of_apply, sectionRowEntry]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff, Fin.val_mk] at *; omega) | omega | (congr 1; apply Subtype.ext; simp only [Prod.mk.injEq, Fin.mk.injEq]; omega)
end

section
variable {n r j : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r)
include h1 h2 h3 h4 h5

theorem columnUnipotent_mul_apply (v : Fin r → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i m : Fin n) :
    (nv Q n r j v * M) i m = M i m + (if h : i.val < r then v ⟨i.val, h⟩ * M ⟨j, h4⟩ m else 0) := by
  rw [mul_apply]
  by_cases hi : i.val < r
  · rw [Fintype.sum_eq_add i ⟨j, h4⟩ (by intro e; simp only [Fin.ext_iff] at e; omega)]
    · simp only [nv, of_apply, if_true, one_mul, dif_pos hi]
      rw [if_neg (by intro e; simp only [Fin.ext_iff] at e; omega), dif_pos (by simp [hi])]
    · intro x ⟨hx1, hx2⟩
      simp only [nv, of_apply]
      rw [if_neg (Ne.symm hx1), dif_neg (by intro h; apply hx2; ext; simp only; omega), zero_mul]
  · rw [Fintype.sum_eq_single i]
    · simp [nv, hi]
    · intro x hx
      simp only [nv, of_apply]
      rw [if_neg (Ne.symm hx), dif_neg (by omega), zero_mul]

theorem mul_upperRightUnipotent_apply (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i m : Fin n) :
    (M * Q.nZS n r (j - 1) z) i m = M i m + (if h : j ≤ m.val then
      ∑ k : Fin r, M i (Fin.castLE (by omega) k) * z (k, ⟨m.val - j, by omega⟩) else 0) := by
  rw [mul_apply]
  have e : ∀ x : Fin n, M i x * Q.nZS n r (j - 1) z x m = (if x = m then M i m else 0) +
      (if h : x.val < r ∧ j ≤ m.val then M i x * z (⟨x.val, h.1⟩, ⟨m.val - j, by omega⟩) else 0) := by
    intro x
    simp only [QS.nZS, of_apply]
    by_cases hx : x = m
    · subst hx; simp only [if_true, mul_one]; rw [dif_neg (by omega), add_zero]
    · rw [if_neg hx, if_neg hx, zero_add]
      by_cases hc : x.val < r ∧ j ≤ m.val
      · rw [dif_pos ⟨hc.1, by omega⟩, dif_pos hc]; congr 3; ext; simp only; omega
      · rw [dif_neg (by omega), dif_neg hc, mul_zero]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m]
  simp only [Finset.mem_univ, if_true]
  congr 1
  by_cases hm : j ≤ m.val
  · rw [dif_pos hm, sum_lt (n := n) (r := r) (by omega)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [dif_pos ⟨k.2, hm⟩]; rfl
    · intro k hk; rw [dif_neg (by omega)]
  · rw [dif_neg hm]; exact Finset.sum_eq_zero fun x _ => by rw [dif_neg (by omega)]

theorem M5 (v : Fin r → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    nv Q n r j v * Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) =
      Q.splitBlockSectionMatrix n r j X (movedUpperCoords Q n r j v yd X yk) yk (fun _ => 0) * Q.nZS n r (j - 1) (columnRowProduct Q n r j v yk) := by
  ext i m
  rw [columnUnipotent_mul_apply Q h1 h2 h3 h4 h5, mul_upperRightUnipotent_apply Q h1 h2 h3 h4 h5, splitBlockSectionMatrix_row Q h1 h2 h3 h4 h5]
  have hs : ∀ hm : j ≤ m.val, ∑ k : Fin r, Q.splitBlockSectionMatrix n r j X (movedUpperCoords Q n r j v yd X yk) yk (fun _ => 0) i
      (Fin.castLE (by omega) k) * columnRowProduct Q n r j v yk (k, ⟨m.val - j, by omega⟩) =
      (if h : i.val < r then v ⟨i.val, h⟩ else if h' : i.val < j then xv Q X v ⟨i.val - r, by omega⟩ else 0) *
        sectionRowEntry Q n r j yk ⟨m.val - r, by omega⟩ := by
    intro hm
    have hy : sectionRowTail Q n r j yk ⟨m.val - j, by omega⟩ = sectionRowEntry Q n r j yk ⟨m.val - r, by omega⟩ := by
      simp only [sectionRowTail]; rw [dif_pos (by show j - r + (m.val - j) < n - r; omega)]; congr 1; ext; show j - r + (m.val - j) = m.val - r; omega
    simp only [columnRowProduct, hy]
    by_cases hi : i.val < r
    · rw [dif_pos hi]
      simp only [splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ _ _ hi]
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · rw [if_pos (by ext; simp)]; ring
      · intro b _ hb; rw [if_neg (by intro e; apply hb; ext; simp only [Fin.ext_iff, Fin.coe_castLE] at e ⊢; omega)]; ring
      · simp
    · rw [dif_neg hi]
      rw [Finset.sum_congr rfl fun k _ => by
        rw [splitBlockSectionMatrix_left Q h1 h2 h3 h4 h5 X _ yk i (Fin.castLE (by omega) k) (by omega) (by simp only [Fin.coe_castLE]; exact k.2)]]
      by_cases hij : i.val < j
      · rw [dif_pos hij, xv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos hij]; simp only [mul_assoc]; rfl
      · rw [dif_neg hij, zero_mul]
        exact Finset.sum_eq_zero fun k _ => by rw [dif_neg hij, zero_mul]
  by_cases hm : j ≤ m.val
  · rw [dif_pos hm, hs hm]
    by_cases hi : i.val < r
    · rw [splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ _ _ hi, splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ _ _ hi, dif_pos hi, dif_pos hi,
        dif_pos (by omega : r ≤ m.val)]
    · rw [dif_neg hi, dif_neg hi, add_zero]
      simp only [QS.splitBlockSectionMatrix, of_apply, movedUpperCoords]
      split_ifs <;> first | rfl | ring1 | (simp; done) | (simp only [mul_zero, zero_mul, add_zero, zero_add, sub_add_cancel]; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def] at *); omega) | skip
  · rw [dif_neg hm, add_zero]
    by_cases hi : i.val < r
    · rw [splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ _ _ hi, splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ _ _ hi, dif_pos hi]
      by_cases hrm : r ≤ m.val
      · rw [dif_pos hrm]; simp only [sectionRowEntry]; split_ifs <;> first | rfl | ring1 | (simp; done) | (simp only [mul_zero, zero_mul, add_zero, zero_add, sub_add_cancel]; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def] at *); omega) | skip
      · rw [dif_neg hrm]; ring
    · rw [dif_neg hi, add_zero]
      have hz : ∀ h : m.val - r < n - r, sectionRowEntry Q n r j yk ⟨m.val - r, h⟩ = 0 := fun h => by
        simp only [sectionRowEntry]; rw [if_neg (by show ¬ (m.val - r = j - r); omega), dif_neg (fun hh => absurd hh.1 (by show ¬ (j - r < m.val - r); omega))]
      simp only [QS.splitBlockSectionMatrix, of_apply, movedUpperCoords]
      split_ifs <;> first | (simp [hz]; done) | rfl | ring1 | (simp; done) | (simp only [mul_zero, zero_mul, add_zero, zero_add, sub_add_cancel]; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def] at *); omega) | skip
end
end ArtinGaloisProofs.ColumnMove
