import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UnitEntryDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaMirabolicDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

theorem last_ne {K : Type} [Field K] {m : ℕ} (x : GL (Fin (m + 1)) K) (hx : HasLastRowZeroOffDiagonal x) : x.val (Fin.last m) (Fin.last m) ≠ 0 := fun h0 => by
  have h1 : (x.val * x.inv) (Fin.last m) (Fin.last m) = 1 := by rw [x.val_inv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_zero] at h1
  · exact zero_ne_one h1
  · intro c _
    refine Fin.lastCases ?_ (fun j => ?_) c
    · rw [h0, zero_mul]
    · rw [hx j.castSucc (by simp), zero_mul]

theorem main : AdelicBasicFactsHold → LocalIwasawaMirabolicDecomposition := by
  intro kit k _ _ m S v ϖ hϖ hv g hg
  have C := kit.cmp k (m + 1)
  have mat := kit.mat (v.adicCompletion k) (m + 1)
  have hx := hg.2 v hv
  have d0 := last_ne _ hx
  obtain ⟨h, -, e⟩ := UnitEntryDecomposition.main (v.adicCompletion k) m (gv v g) (Units.mk0 _ d0) rfl
  have r0 : (row fun j : Fin m => (gv v g).val (Fin.last m) j.castSucc / ((Units.mk0 _ d0 : (v.adicCompletion k)ˣ) : v.adicCompletion k)) = (1 : GL (Fin (m + 1)) (v.adicCompletion k)) := by
    have z : (fun j : Fin m => (gv v g).val (Fin.last m) j.castSucc / ((Units.mk0 _ d0 : (v.adicCompletion k)ˣ) : v.adicCompletion k)) = 0 := funext fun j => by
      rw [hx j.castSucc (by simp), zero_div]; rfl
    have c0 : (col m (0 : Fin m → v.adicCompletion k) : GL (Fin (m + 1)) (v.adicCompletion k)) = 1 := by
      have := (mat.col m (0 : Fin m → v.adicCompletion k) 0).2.1
      rw [add_zero] at this
      exact mul_eq_left.1 this.symm
    rw [z]; unfold EigenvectorFromZeros.row; rw [neg_zero, c0]
    exact Units.ext (by simp [transposeInverse₃])
  obtain ⟨l, ⟨n, κ, hn, hκ, eh⟩, -⟩ := kit.iwasawaStatement k v m ϖ hϖ h
  refine ⟨g * (finitePlaceEmbedding v (gv v g))⁻¹, ⟨?_, fun u hu => ?_⟩, ?_, Units.mk0 _ d0,
    (fun i : Fin m => (gv v g).val i.castSucc (Fin.last m) / ((Units.mk0 _ d0 : (v.adicCompletion k)ˣ) : v.adicCompletion k)), n, κ, l, hn, hκ, ?_⟩
  · rw [map_mul, map_inv, (C.jF v _).1, inv_one, mul_one]; exact hg.1
  · by_cases huv : u = v
    · subst huv; rw [map_mul, map_inv, (C.jF u _).2.1, mul_inv_cancel]; exact centreMirabolic_identity
    · rw [map_mul, map_inv, (C.jF v _).2.2 u huv, inv_one, mul_one]; exact hg.2 u hu
  · rw [map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  · rw [r0, mul_one, ← mul_assoc, ← UnitEntryDecomposition.scalarMatrix_succ_mul_comm, eh] at e
    rw [← e, inv_mul_cancel_right]

end GeneralLinearForms.Proofs₂.IwasawaMirabolicDecomposition
