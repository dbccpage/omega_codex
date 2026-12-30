import Gln.ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

omit [IsCMField k] in
theorem cpt_emb (w : RamanujanSelberg.Pl k) (ι : ℂ →ₙ+* RamanujanSelberg.Ad k) (hι : ∀ z, (ι z).2 = 0) (y : GL (Fin r) ℂ) :
    cpt w (RamanujanSelberg.emb ι y) = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  show ((1 + ((y : Matrix (Fin r) (Fin r) ℂ) - 1).map ι : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 w =
    ((1 : GL (Fin r) (w.adicCompletion k)) : Matrix (Fin r) (Fin r) (w.adicCompletion k)) i j
  rw [Matrix.add_apply, Matrix.map_apply]
  have e : ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j + ι (((y : Matrix (Fin r) (Fin r) ℂ) - 1) i j)).2 =
      ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 + (ι (((y : Matrix (Fin r) (Fin r) ℂ) - 1) i j)).2 := rfl
  rw [e, hι, add_zero]
  rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

theorem localComponent_complexPlaceEmbedding (w : RamanujanSelberg.Pl k) (w' : InfinitePlace k) (y : GL (Fin r) ℂ) : cpt w (complexPlaceInclusion₂ w' y) = 1 :=
  cpt_emb w _ (fun _ => rfl) y

theorem localComponent_mul_complexPlaceEmbedding (w : RamanujanSelberg.Pl k) (w' : InfinitePlace k) (a : RamanujanSelberg.G k r) (y : GL (Fin r) ℂ) :
    cpt w (a * complexPlaceInclusion₂ w' y) = cpt w a := by
  rw [map_mul, localComponent_complexPlaceEmbedding, mul_one]

theorem der_eq_zero (d : List (LieAlgebraBasisIndex k r)) (h : RamanujanSelberg.G k r → ℂ) (a : RamanujanSelberg.G k r)
    (hv : ∀ x : RamanujanSelberg.G k r, (∀ w, cpt w x = cpt w a) → h x = 0) :
    ∀ x : RamanujanSelberg.G k r, (∀ w, cpt w x = cpt w a) → der d h x = 0 := by
  induction d with
  | nil => exact hv
  | cons b d ih =>
    intro x hx
    show RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X (der d h) x = 0
    unfold RamanujanSelberg.lie
    have : (fun t : ℝ => der d h (x * complexPlaceInclusion₂ b.1 (Matrix.isUnit_exp ((t : ℂ) • b.X)).unit)) = fun _ => 0 := by
      funext t
      exact ih _ fun w => by rw [localComponent_mul_complexPlaceEmbedding, hx]
    rw [this, deriv_const]
end ArtinGaloisProofs.SliceL2Bound
