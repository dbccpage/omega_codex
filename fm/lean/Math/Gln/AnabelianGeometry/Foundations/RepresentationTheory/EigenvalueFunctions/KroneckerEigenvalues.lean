import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.BlockSum

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial Matrix

variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H]

theorem nat_one_le_mul_of_one_le {N N' : ℕ} (h : 1 ≤ N) (h' : 1 ≤ N') : 1 ≤ N * N' := by
  simpa using Nat.mul_le_mul h h'

theorem isRep_blk {Hs : Subgroup H} {n m : ℕ}
    (ρ : Hs →* GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (σ : Hs →* GeneralLinearGroup (Fin m) (PadicAlgCl l))
    (hρ : IsRep l Hs ρ) (hσ : IsRep l Hs σ) : IsRep l Hs (repBlockSum l ρ σ) := by
  obtain ⟨hc, N, hN, hm⟩ := hρ
  obtain ⟨hc', N', hN', hm'⟩ := hσ
  refine ⟨fun i j => ?_, N * N', nat_one_le_mul_of_one_le hN hN', fun h i j => ?_⟩
  · simp only [repBlockSum_apply, reindex_apply, submatrix_apply]
    generalize finSumFinEquiv.symm i = p
    generalize finSumFinEquiv.symm j = q
    rcases p with a | a <;> rcases q with b | b <;> simp <;>
      first | exact hc a b | exact hc' a b | exact continuous_const
  · simp only [repBlockSum_apply, reindex_apply, submatrix_apply]
    generalize finSumFinEquiv.symm i = p
    generalize finSumFinEquiv.symm j = q
    rcases p with a | a <;> rcases q with b | b <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact padicCyclotomicIntegers_mono l (dvd_mul_right N N') (hm h a b)
    · exact (PadicCyclotomicIntegers l (N * N')).zero_mem
    · exact (PadicCyclotomicIntegers l (N * N')).zero_mem
    · exact padicCyclotomicIntegers_mono l (dvd_mul_left N' N) (hm' h a b)

theorem isRep_repKronecker {Hs : Subgroup H} {n m : ℕ}
    (ρ : Hs →* GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (σ : Hs →* GeneralLinearGroup (Fin m) (PadicAlgCl l))
    (hρ : IsRep l Hs ρ) (hσ : IsRep l Hs σ) : IsRep l Hs (repKronecker l ρ σ) := by
  obtain ⟨hc, N, hN, hm⟩ := hρ
  obtain ⟨hc', N', hN', hm'⟩ := hσ
  refine ⟨fun i j => ?_, N * N', nat_one_le_mul_of_one_le hN hN', fun h i j => ?_⟩
  · simp only [repKronecker_apply, reindex_apply, submatrix_apply, kroneckerMap_apply]
    exact (hc _ _).mul (hc' _ _)
  · simp only [repKronecker_apply, reindex_apply, submatrix_apply, kroneckerMap_apply]
    exact mul_mem (padicCyclotomicIntegers_mono l (dvd_mul_right N N') (hm h _ _))
      (padicCyclotomicIntegers_mono l (dvd_mul_left N' N) (hm' h _ _))

theorem isRep_trivial {Hs : Subgroup H} (n : ℕ) :
    IsRep l Hs (1 : Hs →* GeneralLinearGroup (Fin n) (PadicAlgCl l)) := by
  refine ⟨fun i j => ?_, 1, le_rfl, fun h i j => ?_⟩
  · show Continuous fun _ : Hs =>
      ((1 : GeneralLinearGroup (Fin n) (PadicAlgCl l)) : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j
    exact continuous_const
  · show ((1 : GeneralLinearGroup (Fin n) (PadicAlgCl l)) : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j
      ∈ PadicCyclotomicIntegers l 1
    rw [Units.val_one]
    by_cases hij : i = j
    · rw [hij, one_apply_eq]; exact (PadicCyclotomicIntegers l 1).one_mem
    · rw [one_apply_ne hij]; exact (PadicCyclotomicIntegers l 1).zero_mem

theorem eigAt_iff_charpoly_eq_prod (io : Qb →+* PadicAlgCl l) {n : ℕ} (M : Matrix (Fin n) (Fin n) (PadicAlgCl l))
    (A : Multiset Qbˣ) :
    EigAt l io M A ↔ M.charpoly = ((A.map fun a : Qbˣ => io (a : Qb)).map fun c => X - C c).prod := by
  unfold EigAt
  simp [Multiset.bind_singleton, Multiset.map_map, Function.comp_def]

theorem eig_blk (io : Qb →+* PadicAlgCl l) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (B : Matrix (Fin m) (Fin m) (PadicAlgCl l))
    (Ap Bp : Multiset Qbˣ) (hA : EigAt l io A Ap) (hB : EigAt l io B Bp) :
    EigAt l io (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) (Ap + Bp) := by
  rw [eigAt_iff_charpoly_eq_prod] at *
  rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂, hA, hB, Multiset.map_add, Multiset.map_add,
    Multiset.prod_add]

theorem eigAt_kroneckerMap (io : Qb →+* PadicAlgCl l) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (B : Matrix (Fin m) (Fin m) (PadicAlgCl l))
    (Ap Bp : Multiset Qbˣ) (hA : EigAt l io A Ap) (hB : EigAt l io B Bp) :
    EigAt l io (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) A B))
      (Ap.bind fun a => Bp.map (a * ·)) := by
  rw [eigAt_iff_charpoly_eq_prod] at *
  rw [charpoly_reindex, charpoly_kronecker_eq_prod_roots, hA, hB, roots_multiset_prod_X_sub_C,
    roots_multiset_prod_X_sub_C]
  congr 2
  simp [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]

theorem eigAt_one (io : Qb →+* PadicAlgCl l) :
    EigAt l io (1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl l)) {1} := by
  rw [eigAt_iff_charpoly_eq_prod]
  simp [charpoly_one]

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
