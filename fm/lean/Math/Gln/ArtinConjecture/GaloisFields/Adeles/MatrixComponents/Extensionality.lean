import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.OnePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.EulerFactorizationComponents
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem cpt_val (u : RamanujanSelberg.Pl k) (a : RamanujanSelberg.G k N) (i j : Fin N) : (cpt u a).val i j = (a.val i j).2 u := rfl

theorem jFin_snd (w u : RamanujanSelberg.Pl k) (y : GL (Fin N) (w.adicCompletion k)) (i j : Fin N) :
    ((RamanujanSelberg.finitePlaceEmbedding w y).val i j).2 u = ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 u +
      RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w ((y.val - 1) i j) u := rfl

theorem jFin_fst (w : RamanujanSelberg.Pl k) (v : InfinitePlace k) (y : GL (Fin N) (w.adicCompletion k)) (i j : Fin N) :
    ((RamanujanSelberg.finitePlaceEmbedding w y).val i j).1 v = ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 v + 0 := rfl

theorem one_snd (u : RamanujanSelberg.Pl k) (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 u = (1 : Matrix (Fin N) (Fin N) (u.adicCompletion k)) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl

theorem one_fst (v : InfinitePlace k) (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 v = (1 : Matrix (Fin N) (Fin N) v.Completion) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl

theorem cpt_jFin_same (w : RamanujanSelberg.Pl k) (y : GL (Fin N) (w.adicCompletion k)) : cpt w (RamanujanSelberg.finitePlaceEmbedding w y) = y := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_val, jFin_snd, one_snd, RestrictedProduct.single_eq_same, Matrix.sub_apply]
  ring

theorem cpt_jFin_ne {u w : RamanujanSelberg.Pl k} (h : u ≠ w) (y : GL (Fin N) (w.adicCompletion k)) : cpt u (RamanujanSelberg.finitePlaceEmbedding w y) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_val, jFin_snd, one_snd, RestrictedProduct.single_eq_of_ne _ _ h, add_zero]
  rfl

theorem infiniteComponent_localInclusion (v : InfinitePlace k) (w : RamanujanSelberg.Pl k) (y : GL (Fin N) (w.adicCompletion k)) : cI v (RamanujanSelberg.finitePlaceEmbedding w y) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [cI, Matrix.map_apply]
  rw [jFin_fst, one_fst, add_zero]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

def fstHom (v : InfinitePlace k) : RamanujanSelberg.Ad k →+* v.Completion where
  toFun x := x.1 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem infiniteComponent_mul₂ (v : InfinitePlace k) (a b : RamanujanSelberg.G k N) : cI v (a * b) = cI v a * cI v b := by
  refine Matrix.ext fun i j => ?_
  have e : ∀ x : RamanujanSelberg.Ad k, x.1 v = fstHom v x := fun _ => rfl
  simp only [cI, Units.val_mul, Matrix.mul_apply, Matrix.map_apply, e, map_sum, map_mul]

theorem ext_cpt {a b : RamanujanSelberg.G k N} (hf : ∀ u, cpt u a = cpt u b) (hi : ∀ v, cI v a = cI v b) : a = b := by
  refine Units.ext (Matrix.ext fun i j => Prod.ext ?_ ?_)
  · funext v
    have := congrFun (congrFun (hi v) i) j
    simp only [cI, Matrix.map_apply] at this
    exact RingEquiv.injective _ this
  · apply RestrictedProduct.ext
    intro u
    have := congrArg (fun c : GL (Fin N) (u.adicCompletion k) => c.val i j) (hf u)
    rw [cpt_val, cpt_val] at this
    convert this using 2 <;> rfl

end ArtinGaloisProofs.EulerFactorizationComponents
