import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.SingleCurve
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.AbstractModelSpecialization

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B
open Classical

def definableConstantsHom (M : FilteredFunctionFieldFamily) (h : ∀ x : M.F, M.io x ∈ M.k1) : M.DX →+* M.k1 :=
  (M.io.comp M.cl).codRestrict M.k1 (fun ta => h (M.cl ta))

theorem definableConstantsHom_alg (M : FilteredFunctionFieldFamily) (h : ∀ x : M.F, M.io x ∈ M.k1) :
    (algebraMap M.k1 M.N).comp (definableConstantsHom M h) = M.io.comp M.cl := RingHom.ext fun _ => rfl

theorem rank_eq_rank_map_definableConstantsHom (hSp2 : MatrixRankSpecialization) (p g : ℕ) (M : FilteredFunctionFieldFamily) (hM : ModXAx p g M)
    {ι : Type} [Fintype ι] [DecidableEq ι] (Mat : Matrix ι ι M.DX) :
    ∀ᶠ o in M.AF, (Mat.map (evalDefinableValue M o)).rank = (Mat.map (definableConstantsHom M hM.2.2.2.2.2.2.2.2.2.2.2.1)).rank := by
  have hM' := hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hio, -, -, -, -, -, -, -, -, hc, -, hcLc, -, -, -⟩ := hM'
  set e := Fintype.equivFin ι
  let Mx : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) (Polynomial M.AA) :=
    fun i j => Polynomial.C (constantsToRegularFunctions M hc (Mat (e.symm i) (e.symm j)))
  have hX : Irreducible ((Polynomial.X : Polynomial M.DX).map M.cl) := by
    rw [Polynomial.map_X]; exact Polynomial.irreducible_X
  have h0 : (((Polynomial.X : Polynomial M.DX).map M.cl).map M.io).eval 0 = 0 := by simp
  filter_upwards [hSp2 p g M hM Polynomial.X Polynomial.monic_X hX 0 h0 _ _ Mx] with o ho
  have h1 := ho 0 (by simp)
  have hl : (Mx.map fun Ps => (Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) 0)) =
      ((Mat.map (evalDefinableValue M o)).map (algebraMap M.k (M.L o))).submatrix e.symm e.symm := by
    ext i j
    show ((Polynomial.C (constantsToRegularFunctions M hc (Mat (e.symm i) (e.symm j)))).map (evalDefinableFunction M o)).eval _ = _
    rw [Polynomial.map_C, Polynomial.eval_C]
    exact RingHom.congr_fun (constantsToRegularFunctions_ev M hc o) _
  have hr : (Mx.map fun Ps => evN M Ps 0) =
      ((Mat.map (definableConstantsHom M hio)).map (algebraMap M.k1 M.N)).submatrix e.symm e.symm := by
    ext i j
    show ((Polynomial.C (constantsToRegularFunctions M hc (Mat (e.symm i) (e.symm j)))).map M.cL).eval 0 = _
    rw [Polynomial.map_C, Polynomial.eval_C]
    exact hcLc _ _
  rw [hl, hr, Matrix.rank_submatrix, Matrix.rank_submatrix, MatrixRankFieldExtension.rank_map_field,
    MatrixRankFieldExtension.rank_map_field] at h1
  exact h1

end HR
end G
end PadicSections
