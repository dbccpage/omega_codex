import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂

theorem ArtinAllFieldsProofs.Z.X.headBases_holds : ArtinAllFieldsProofs.Z.X.HeadBases := by
  unfold ArtinAllFieldsProofs.Z.X.HeadBases
  intro k K _ _ _ _ _ N
  classical
  let T : LinearMap.BilinForm k (SquareMatrix₂ N K) :=
    LinearMap.mk₂ k (fun x y => Algebra.trace k K (x * y).trace)
      (fun a b c => by simp [add_mul])
      (fun a b c => by simp [Matrix.trace_smul])
      (fun a b c => by simp [mul_add])
      (fun a b c => by simp [Matrix.trace_smul])
  have hT : T.Nondegenerate := by
    have key : ∀ x : SquareMatrix₂ N K, (∀ y : SquareMatrix₂ N K, Algebra.trace k K (x * y).trace = 0) → x = 0 := by
      intro x hx
      ext i j
      refine (traceForm_nondegenerate k K).1 (x i j) fun c => ?_
      have := hx (Matrix.single j i c)
      simpa [Matrix.trace_mul_single, Algebra.traceForm_apply] using this
    refine ⟨fun x hx => key x hx, fun y hy => key y fun x => ?_⟩
    have := hy x
    simpa [T, Matrix.trace_mul_comm y x] using this
  let b := Module.finBasis k (SquareMatrix₂ N K)
  exact ⟨{ b := b, d := LinearMap.BilinForm.dualBasis T hT b,
           dual := fun i j => by
             have := LinearMap.BilinForm.apply_dualBasis_left (B := T) hT b i j
             simpa [T, eq_comm] using this }⟩
