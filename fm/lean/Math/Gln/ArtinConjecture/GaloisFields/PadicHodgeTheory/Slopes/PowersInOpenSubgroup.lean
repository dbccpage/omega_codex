import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
open scoped Matrix
open Polynomial

noncomputable section
namespace ArtinGaloisProofs.SlopeUniqueness

theorem charpoly_conjugate {K : Type} [Field K] {d : ℕ} (Q : GL (Fin d) K) (A : Matrix (Fin d) (Fin d) K) :
    (TameTaylorWilesSystems.PowerSumTriangular.conjugation₂ Q A).charpoly = A.charpoly := by
  rw [TameTaylorWilesSystems.PowerSumTriangular.conjugation₂, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj Q A

theorem roots_charpoly_upperTriangular {K : Type} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (hM : M.BlockTriangular id) :
    M.charpoly.roots = (Finset.univ.val.map fun i => M i i) := by
  rw [Matrix.charpoly_of_isUpperTriangular M hM]
  have : (∏ i : Fin d, (X - C (M i i))) = ((Finset.univ.val.map fun i => M i i).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem roots_pow {K : Type} [Field K] [IsAlgClosed K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    (A ^ k).charpoly.roots = A.charpoly.roots.map (· ^ k) := by
  obtain ⟨Q, hQ⟩ := TameTaylorWilesSystems.PowerSumTriangular.tri d A
  have hk : (TameTaylorWilesSystems.PowerSumTriangular.conjugation₂ Q A ^ k).BlockTriangular id := hQ.pow k
  rw [← charpoly_conjugate Q (A ^ k), ← TameTaylorWilesSystems.PowerSumTriangular.matrixConj_pow, ← charpoly_conjugate Q A, roots_charpoly_upperTriangular _ hk, roots_charpoly_upperTriangular _ hQ, Multiset.map_map]
  congr 1
  funext i
  exact TameTaylorWilesSystems.PowerSumTriangular.upperTriangular_pow_diag hQ k i

theorem pow_mem_open {p : ℕ} [Fact p.Prime] {G : Subgroup (PadicHodge.Γ p)} (hG : IsOpen (G : Set (PadicHodge.Γ p)))
    (g : PadicHodge.Γ p) : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ G := by
  have : Finite (PadicHodge.Γ p ⧸ G) := Subgroup.quotient_finite_of_isOpen G hG
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => ((g ^ k : PadicHodge.Γ p) : PadicHodge.Γ p ⧸ G))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨k + 1, k.succ_pos, ?_⟩
  have := QuotientGroup.eq.1 e
  rwa [add_assoc, pow_add, ← mul_assoc, inv_mul_cancel, one_mul] at this

end ArtinGaloisProofs.SlopeUniqueness
