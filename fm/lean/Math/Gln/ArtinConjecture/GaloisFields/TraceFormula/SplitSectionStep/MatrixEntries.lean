import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.FibreMeasures
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.TriangularShears
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

section Acc
variable {K : Type} [Zero K] {n r m : ℕ}
def lowerLeftBlockEntry (X : Fin (m - r) × Fin r → K) (i k : ℕ) : K :=
  if h : r ≤ i ∧ i < m ∧ k < r then X (⟨i - r, by omega⟩, ⟨k, h.2.2⟩) else 0
def deltaCoordEntry (yd : QL.TYd n r m → K) (i c : ℕ) : K :=
  if h : r ≤ i ∧ i < c ∧ c < n ∧ ¬ (m - r ≤ i - r ∧ n - 2 * r + (m + r - n) ≤ c - r) then
    yd ⟨(⟨i - r, by omega⟩, ⟨c - r, by omega⟩), by simp only [Fin.lt_def]; omega, h.2.2.2⟩ else 0
def baseCoordEntry (yk : QL.TYk n r m → K) (i c : ℕ) : K :=
  if h : r ≤ i ∧ i < c ∧ c < n ∧ (m - r ≤ i - r ∧ n - 2 * r + (m + r - n) ≤ c - r) then
    yk ⟨(⟨i - r, by omega⟩, ⟨c - r, by omega⟩), by simp only [Fin.lt_def]; omega, h.2.2.2.1, h.2.2.2.2⟩ else 0
def upperRightBlockEntry (z : Fin r × Fin (n - m - 1) → K) (i c : ℕ) : K :=
  if h : i < r ∧ m + 1 ≤ c ∧ c < n then z (⟨i, h.1⟩, ⟨c - m - 1, by omega⟩) else 0

theorem lowerLeftBlockEntry_eq_zero (X : Fin (m - r) × Fin r → K) (i k : ℕ) (h : ¬ (r ≤ i ∧ i < m ∧ k < r)) : lowerLeftBlockEntry X i k = 0 := dif_neg h
theorem deltaCoordEntry_eq_zero (yd : QL.TYd n r m → K) (i c : ℕ)
    (h : ¬ (r ≤ i ∧ i < c ∧ c < n ∧ ¬ (m - r ≤ i - r ∧ n - 2 * r + (m + r - n) ≤ c - r))) : deltaCoordEntry yd i c = 0 := dif_neg h
theorem baseCoordEntry_eq_zero (yk : QL.TYk n r m → K) (i c : ℕ)
    (h : ¬ (r ≤ i ∧ i < c ∧ c < n ∧ (m - r ≤ i - r ∧ n - 2 * r + (m + r - n) ≤ c - r))) : baseCoordEntry yk i c = 0 := dif_neg h
theorem upperRightBlockEntry_eq_zero (z : Fin r × Fin (n - m - 1) → K) (i c : ℕ) (h : ¬ (i < r ∧ m + 1 ≤ c ∧ c < n)) : upperRightBlockEntry z i c = 0 :=
  dif_neg h
theorem upperRightBlockEntry_zero (i c : ℕ) : upperRightBlockEntry (n := n) (r := r) (m := m) (fun _ => (0 : K)) i c = 0 := by
  unfold upperRightBlockEntry; split_ifs <;> rfl
end Acc

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem splitBlockSectionMatrix_apply (n r m : ℕ) (X : Fin (m - r) × Fin r → Q.x.K) (yd : QL.TYd n r m → Q.x.K)
    (yk : QL.TYk n r m → Q.x.K) (z : Fin r × Fin (n - m - 1) → Q.x.K) (i c : Fin n) :
    Q.splitBlockSectionMatrix n r m X yd yk z i c = if i = c then 1 else
      baseCoordEntry yk i c + deltaCoordEntry yd i c + lowerLeftBlockEntry X i c + upperRightBlockEntry z i c := by
  unfold QS.splitBlockSectionMatrix baseCoordEntry deltaCoordEntry lowerLeftBlockEntry upperRightBlockEntry
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp | skip

theorem upperRightUnipotent_apply₂ (n r m : ℕ) (hm : r ≤ m) (z : Fin r × Fin (n - m - 1) → Q.x.K) (i c : Fin n) :
    Q.nZS n r m z i c = (if i = c then 1 else 0) + upperRightBlockEntry z i c := by
  unfold QS.nZS upperRightBlockEntry
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp | skip

theorem factoredUnipotentSection_apply (n r m : ℕ) (hm : r ≤ m) (X : Fin (m - r) × Fin r → Q.x.K) (yd : QL.TYd n r m → Q.x.K)
    (yk : QL.TYk n r m → Q.x.K) (z : Fin r × Fin (n - m - 1) → Q.x.K) (i c : Fin n) :
    Q.factoredUnipotentSection n r m X yd yk z i c = (if i = c then 1 else 0) + baseCoordEntry yk i c + deltaCoordEntry yd i c + lowerLeftBlockEntry X i c +
      upperRightBlockEntry z i c + ∑ b : Fin n, lowerLeftBlockEntry X i b * upperRightBlockEntry z b c := by
  rw [QS.factoredUnipotentSection, Matrix.mul_apply]
  have e : ∀ b : Fin n, Q.splitBlockSectionMatrix n r m X yd yk (fun _ => 0) i b * Q.nZS n r m z b c =
      (if b = c then (if i = c then 1 else 0) + baseCoordEntry yk i c + deltaCoordEntry yd i c + lowerLeftBlockEntry X i c else 0) +
      ((if i = b then upperRightBlockEntry z b c else 0) + lowerLeftBlockEntry X i b * upperRightBlockEntry z b c) := by
    intro b
    rw [splitBlockSectionMatrix_apply, upperRightUnipotent_apply₂ Q n r m hm, upperRightBlockEntry_zero, add_zero]
    by_cases hbc : b = c
    · subst hbc
      by_cases hib : i = b
      · subst hib
        have h1 : baseCoordEntry yk i i = 0 := baseCoordEntry_eq_zero _ _ _ (by omega)
        have h2 : deltaCoordEntry yd i i = 0 := deltaCoordEntry_eq_zero _ _ _ (by omega)
        have h3 : lowerLeftBlockEntry X i i = 0 := lowerLeftBlockEntry_eq_zero _ _ _ (by omega)
        have h4 : upperRightBlockEntry z i i = 0 := upperRightBlockEntry_eq_zero _ _ _ (by omega)
        simp [h1, h2, h3, h4]
      · have h4 : upperRightBlockEntry z b b = 0 := upperRightBlockEntry_eq_zero _ _ _ (by omega)
        simp [hib, h4]
    · by_cases hib : i = b
      · subst hib
        have h3 : lowerLeftBlockEntry X i i = 0 := lowerLeftBlockEntry_eq_zero _ _ _ (by omega)
        simp [hbc, h3]
      · simp only [if_neg hbc, if_neg hib, mul_zero, zero_add, add_mul]
        by_cases hz : b.val < r ∧ m + 1 ≤ c.val ∧ c.val < n
        · have h1 : baseCoordEntry yk i b = 0 := baseCoordEntry_eq_zero _ _ _ (by omega)
          have h2 : deltaCoordEntry yd i b = 0 := deltaCoordEntry_eq_zero _ _ _ (by omega)
          simp [h1, h2]
        · simp [upperRightBlockEntry_eq_zero z b c hz]
  rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c,
    Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, if_true]
  ring

theorem rowUnipotent_apply (n r j : ℕ) (hj : r < j) (v : Fin r → Q.x.K) (i c : Fin n) :
    lowerUnipotentRow n r j v i c = (if i = c then 1 else 0) + (if h : i.val + 1 = j ∧ c.val < r then v ⟨c.val, h.2⟩ else 0) := by
  unfold lowerUnipotentRow
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp | skip

theorem colUnipotent_apply (n r j : ℕ) (hj : r < j) (v : Fin r → Q.x.K) (i c : Fin n) :
    upperUnipotentColumn n r j v i c = (if i = c then 1 else 0) + (if h : c.val = j ∧ i.val < r then v ⟨i.val, h.2⟩ else 0) := by
  unfold upperUnipotentColumn
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp | skip

theorem sX_eJS_apply (n r j : ℕ) (hj : j + r ≤ n) (hn : 2 * r < n) (i c : Fin n) :
    Q.sX n r (Q.shiftedIndicatorMatrix n r j) i c = (if i = c then 1 else 0) +
      (if c.val < r ∧ i.val = n - r + c.val then 2 * Q.dv else 0) := by
  unfold QS.sX QS.shiftedIndicatorMatrix
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp | skip

end ArtinGaloisProofs.TriangularShearMeasure
