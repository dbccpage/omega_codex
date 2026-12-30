import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.ConjugationMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure

section gen
variable {R : Type*} [CommRing R] {N r : ℕ}

def iM (N r : ℕ) (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) : Matrix (Fin N) (Fin N) R := of fun i j =>
  if h : r ≤ i.val ∧ i.val < N - r ∧ r ≤ j.val ∧ j.val < N - r then q ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩
  else if i = j then 1 else 0

def blk (N r : ℕ) (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R := of fun a b =>
  M ⟨a.val + r, by omega⟩ ⟨b.val + r, by omega⟩

theorem row_mid (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) (M : Matrix (Fin N) (Fin N) R) (i j : Fin N)
    (hi : r ≤ i.val ∧ i.val < N - r) :
    (iM N r q * M) i j = ∑ a : Fin (N - 2 * r), q ⟨i.val - r, by omega⟩ a * M ⟨a.val + r, by omega⟩ j := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (fun a : Fin (N - 2 * r) => (⟨a.val + r, by omega⟩ : Fin N))
    (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) _ _ (fun l hl => ?_) (fun a => ?_)).symm
  · have : ¬ (r ≤ l.val ∧ l.val < N - r) := fun h => hl ⟨⟨l.val - r, by omega⟩, Fin.ext (by simp; omega)⟩
    have hne : i ≠ l := fun e => this (e ▸ hi)
    simp only [iM, of_apply]
    rw [dif_neg (fun h => this ⟨h.2.2.1, h.2.2.2⟩), if_neg hne, zero_mul]
  · simp only [iM, of_apply]
    rw [dif_pos ⟨hi.1, hi.2, by omega, by omega⟩]
    congr 2
    exact Fin.ext (by simp)

theorem row_out (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) (M : Matrix (Fin N) (Fin N) R) (i j : Fin N)
    (hi : ¬ (r ≤ i.val ∧ i.val < N - r)) : (iM N r q * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [iM, of_apply]
    rw [dif_neg (fun h => hi ⟨h.1, h.2.1⟩)]; simp
  · intro l _ hl
    simp only [iM, of_apply]
    rw [dif_neg (fun h => hi ⟨h.1, h.2.1⟩), if_neg (Ne.symm hl), zero_mul]
  · simp

theorem blk_iM_mul (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) (M : Matrix (Fin N) (Fin N) R) :
    blk N r (iM N r q * M) = q * blk N r M := by
  ext a b
  simp only [blk, of_apply]
  rw [row_mid q M _ _ ⟨by show r ≤ a.val + r; omega, by show a.val + r < N - r; omega⟩, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  exact Fin.ext (by simp)

theorem iM_mul (q q' : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) :
    iM N r q * iM N r q' = iM N r (q * q') := by
  ext i j
  by_cases hi : r ≤ i.val ∧ i.val < N - r
  · rw [row_mid q _ i j hi]
    by_cases hj : r ≤ j.val ∧ j.val < N - r
    · simp only [iM, of_apply]
      rw [dif_pos ⟨hi.1, hi.2, hj.1, hj.2⟩, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dif_pos ⟨by show r ≤ a.val + r; omega, by show a.val + r < N - r; omega, hj.1, hj.2⟩]
      congr 2
      exact Fin.ext (by simp)
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      simp only [iM, of_apply]
      rw [dif_neg (fun h => hj ⟨h.2.2.1, h.2.2.2⟩), if_neg hne]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [dif_neg (fun h => hj ⟨h.2.2.1, h.2.2.2⟩), if_neg (fun e => hj (by rw [← e]; simp; omega)), mul_zero]
  · rw [row_out q _ i j hi]
    simp only [iM, of_apply]
    rw [dif_neg (fun h => hi ⟨h.1, h.2.1⟩), dif_neg (fun h => hi ⟨h.1, h.2.1⟩)]

theorem iM_one : iM N r (1 : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) = 1 := by
  ext i j
  simp only [iM, of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem iM_map {S : Type*} [CommRing S] (f : R →+* S) (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) :
    (iM N r q).map f = iM N r (q.map f) := by
  ext i j
  simp only [iM, of_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem blk_map {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix (Fin N) (Fin N) R) :
    (blk N r M).map f = blk N r (M.map f) := by
  ext a b; simp [blk]

end gen
end ArtinGaloisProofs.UnipotentBlockFibration
