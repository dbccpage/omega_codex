import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.TriangularSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem longElement_conj_apply {K : Type} [CommRing K] {n : ℕ} (X : GL (Fin n) K) (a c : Fin n) :
    (wl n * X * wl n).val a c = X.val (Fin.rev a) (Fin.rev c) := by
  simp only [Units.val_mul, Matrix.mul_apply, wl, Matrix.submatrix_apply, Matrix.one_apply, Fin.revPerm_apply,
    Equiv.refl_apply, ite_mul, one_mul, zero_mul, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero,
    Fin.rev_eq_iff, Finset.sum_ite_eq']
  have e : ∀ x : Fin n, (a = x.rev) ↔ (x = a.rev) := fun x => ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem longElement_conj_mem_lowerTriangularGL {K : Type} [Field K] {n : ℕ} {b : GL (Fin n) K} (hb : b ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K))) :
    wl n * b * wl n ∈ (LT : Subgroup (GL (Fin n) K)) :=
  mem_LT.2 fun a c h => by rw [longElement_conj_apply]; exact mem_upperTriangularGL_iff.1 hb _ _ (Fin.rev_lt_rev.2 h)

variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}

end GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl
