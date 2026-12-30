import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.TriangularCharpoly
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.ExteriorPower
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.Triangularization
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.TriangularEigenvalues

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial PadicSections.G.CompoundMatrix

noncomputable def ExteriorPowerMatrixHom (k : Type*) [Field k] (m i : ℕ) :
    Matrix (Fin m) (Fin m) k →* Matrix (Set.powersetCard (Fin m) i) (Set.powersetCard (Fin m) i) k where
  toFun := cmp m i
  map_one' := cmp_one m i
  map_mul' := cmp_mul m i

noncomputable def ExteriorPowerMatrixHomFin (k : Type*) [Field k] (m i : ℕ) :
    Matrix (Fin m) (Fin m) k →* Matrix (Fin (Fintype.card (Set.powersetCard (Fin m) i)))
      (Fin (Fintype.card (Set.powersetCard (Fin m) i))) k where
  toFun A := Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (cmp m i A)
  map_one' := by simp [cmp_one]
  map_mul' A B := by
    simp only [cmp_mul, Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem roots_charpoly_compound {k : Type*} [Field k] [IsAlgClosed k] (m i : ℕ)
    (A : Matrix (Fin m) (Fin m) k) :
    (cmp m i A).charpoly.roots = (A.charpoly.roots.powersetCard i).map Multiset.prod := by
  obtain ⟨P, T, b, hP, hb, hT, h⟩ := MatrixTriangularization.tri m A
  have h1 : A.charpoly = T.charpoly := BlockTriangularCharpoly.charpoly_sim A P T hP h
  have hPc : IsUnit (cmp m i P) := hP.map (ExteriorPowerMatrixHom k m i)
  have h2 : (cmp m i A).charpoly = (cmp m i T).charpoly :=
    BlockTriangularCharpoly.charpoly_sim _ _ _ hPc (by rw [← cmp_mul, h, cmp_mul])
  rw [h2, h1, CompoundMatrixTriangularRoots.cmp_roots_tri T b hb hT]

theorem exteriorPowerEigenvalues_holds : ExteriorPowerEigenvalues₂ := by
  intro k _ _ G _ m U i
  refine ⟨_, (Units.map (ExteriorPowerMatrixHomFin k m i)).comp U, fun g => ?_⟩
  simp only [MonoidHom.comp_apply, Units.coe_map]
  change (Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _)
    (cmp m i ((U g).1 : Matrix (Fin m) (Fin m) k))).charpoly.roots = _
  rw [Matrix.charpoly_reindex, roots_charpoly_compound]

end GreenBrauerCharacters
end G
end PadicSections
