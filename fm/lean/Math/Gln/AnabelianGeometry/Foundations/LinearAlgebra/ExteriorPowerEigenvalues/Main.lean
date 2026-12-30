import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.BasisModuloIdeal
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ExteriorPowerEigenvalues.Triangularization
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ExteriorPowerEigenvalues.MatrixEntries
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ExteriorPowerEigenvalues.Minors
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ExteriorPowerEigenvalues.SubsetProducts

namespace PadicSections
namespace G

open Module Set.powersetCard Polynomial

theorem exteriorPower_matrix_entry_eq_det_minor {F I : Type} [Field F] [Fintype I] [DecidableEq I] (n : ℕ) (M : Matrix I I F)
    (s t : Set.powersetCard (Fin (Fintype.card I)) n) :
    LinearMap.toMatrix (((Pi.basisFun F I).reindex (Fintype.equivFin I)).exteriorPower n)
      (((Pi.basisFun F I).reindex (Fintype.equivFin I)).exteriorPower n) (exteriorPower.map n (Matrix.toLin' M)) s t =
    (Matrix.of fun a b => M ((Fintype.equivFin I).symm (ofFinEmbEquiv.symm s b)) ((Fintype.equivFin I).symm (ofFinEmbEquiv.symm t a))).det := by
  rw [ExteriorPowerEntries.ent]
  congr 1
  ext a b
  simp [Basis.reindex_apply]

theorem roots_charpoly_exteriorPower_map {F I : Type} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I] (n : ℕ) (M : Matrix I I F) :
    (exteriorPower.map n (Matrix.toLin' M)).charpoly.roots = (M.charpoly.roots.powersetCard n).map Multiset.prod := by
  obtain ⟨k, c, hc⟩ := EndomorphismTriangularization.tri F (I → F) (Matrix.toLin' M)
  let T : Matrix (Fin k) (Fin k) F := fun a b => c.repr (Matrix.toLin' M (c b)) a
  have hT : ∀ a b, b < a → T a b = 0 := hc
  have h1 : LinearMap.toMatrix (c.exteriorPower n) (c.exteriorPower n) (exteriorPower.map n (Matrix.toLin' M)) = ExteriorPowerRoots.MinorsMatrix T := by
    ext s t
    rw [ExteriorPowerEntries.ent]
    rfl
  have h2 : M.charpoly = T.charpoly := by
    rw [← Matrix.charpoly_toLin' M, ← LinearMap.charpoly_toMatrix (Matrix.toLin' M) c]
    congr 1
    ext a b
    rw [LinearMap.toMatrix_apply]
  rw [← LinearMap.charpoly_toMatrix _ (c.exteriorPower n), h1, ExteriorPowerRoots.roots_charpoly_minorMatrix T hT, h2,
    Matrix.charpoly_of_isUpperTriangular T (fun a b h => hT a b h), ExteriorPowerRoots.roots_prod_sub]
  exact SubsetProductMultisets.ms k n (fun a => T a a)

theorem exteriorPower_statement_holds : PadicSections.G.TowerRegulators.Exd := by
  intro F I _ _ _ _ n
  let e0 := Fintype.equivFin I
  let B := ((Pi.basisFun F I).reindex e0).exteriorPower n
  let eS := Fintype.equivFin (Set.powersetCard (Fin (Fintype.card I)) n)
  let L : Matrix I I F → Matrix (Set.powersetCard (Fin (Fintype.card I)) n) (Set.powersetCard (Fin (Fintype.card I)) n) F :=
    fun M => LinearMap.toMatrix B B (exteriorPower.map n (Matrix.toLin' M))
  let Pq : Set.powersetCard (Fin (Fintype.card I)) n → Set.powersetCard (Fin (Fintype.card I)) n → MvPolynomial (I × I) ℤ :=
    fun s t => (Matrix.of fun a b => (MvPolynomial.X (e0.symm (ofFinEmbEquiv.symm s b), e0.symm (ofFinEmbEquiv.symm t a)) : MvPolynomial (I × I) ℤ)).det
  refine ⟨Fintype.card (Set.powersetCard (Fin (Fintype.card I)) n),
    { toFun := fun M => Matrix.reindex eS eS (L M)
      map_one' := ?_
      map_mul' := ?_ }, fun i j => Pq (eS.symm i) (eS.symm j), ?_⟩
  · simp only [L, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv]
  · intro M N
    simp only [L, Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp B B B, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
  · intro M
    refine ⟨?_, ?_⟩
    · intro i j
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply, Matrix.submatrix_apply, L, B, Pq]
      rw [exteriorPower_matrix_entry_eq_det_minor, ← AlgHom.coe_toRingHom, RingHom.map_det]
      congr 1
      ext a b
      simp [e0]
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.charpoly_reindex, L]
      rw [LinearMap.charpoly_toMatrix]
      exact roots_charpoly_exteriorPower_map n M

end G
end PadicSections
