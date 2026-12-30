import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentTiling.CoordinatePositions
import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentTiling.TriangularTiling
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.CornerMinors
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentTiling
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces
open ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] {N r : ℕ}

theorem dep {M M' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM : HasUnipotentSliceShape N r M) (hM' : HasUnipotentSliceShape N r M') (c c' : YCo k N r)
    (i j : Fin N) (hij : i < j) (hMe : ∀ l, i < l → l < j → M i l = M' i l)
    (hce : ∀ l, i < l → l < j → yM N r c l j = yM N r c' l j) :
    (M * yM N r c) i j - yM N r c i j - M i j = (M' * yM N r c') i j - yM N r c' i j - M' i j := by
  have key : ∀ (X : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (d : YCo k N r), HasUnipotentSliceShape N r X →
      (X * yM N r d) i j - yM N r d i j - X i j = ∑ l, if i < l ∧ l < j then X i l * yM N r d l j else 0 := by
    intro X d hX
    have hterm : ∀ l, X i l * yM N r d l j = ((if l = i then yM N r d i j else 0) + (if l = j then X i j else 0)) +
        (if i < l ∧ l < j then X i l * yM N r d l j else 0) := fun l => by
      by_cases h1 : l = i
      · subst h1
        simp [hX.1, hij.ne]
      by_cases h2 : l = j
      · subst h2
        simp [yM_diag_eq_one, h1]
      by_cases h3 : i < l ∧ l < j
      · simp [h1, h2, h3]
      · simp only [if_neg h1, if_neg h2, if_neg h3, add_zero]
        rcases lt_or_gt_of_ne h1 with hl | hl
        · rw [hX.2 i l (Ne.symm h1) (fun hp => absurd hp.1 (not_lt.2 hl.le)), zero_mul]
        · have : j < l := lt_of_le_of_ne (not_lt.1 fun h => h3 ⟨hl, h⟩) (Ne.symm h2)
          rw [yM_eq_zero_of_not_isP d l j h2 (fun hp => absurd hp.1 (not_lt.2 this.le)), mul_zero]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    abel
  rw [key M c hM, key M' c' hM']
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [hMe l h.1 h.2, hce l h.1 h.2]
  · rfl

def rk (t : UnipotentCoordinateIndex N r) : ℕ := (pos t).1.val + (N - (pos t).2.val)

theorem rk_idx (i j : Fin N) (h : IsCoordinatePosition N r i j) : rk (idx i j h) = i.val + (N - j.val) := by
  simp [rk, pos_idx]

theorem CEsymm_co (X : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (s : UnipotentCoordinateIndex N r) :
    (CoordinateFamilyEquiv k N r).symm (co X) s = X (pos s).1 (pos s).2 := by
  rcases s with p | p <;> rfl

theorem col_dep (b b' : UnipotentCoordinateIndex N r → RamanujanSelberg.Ad k) (s : UnipotentCoordinateIndex N r) (h : ∀ t, rk s < rk t → b t = b' t) (l : Fin N)
    (hl : (pos s).1 < l) (hlj : l < (pos s).2) :
    yM N r (CoordinateFamilyEquiv k N r b) l (pos s).2 = yM N r (CoordinateFamilyEquiv k N r b') l (pos s).2 := by
  by_cases hp : IsCoordinatePosition N r l (pos s).2
  · rw [yM_CE_apply_of_isP b _ _ hp, yM_CE_apply_of_isP b' _ _ hp]
    refine h _ ?_
    rw [rk_idx]
    have h1 : (pos s).1.val < l.val := hl
    simp only [rk]
    have := (pos s).2.isLt
    omega
  · rw [yM_eq_zero_of_not_isP _ _ _ (ne_of_lt hlj) hp, yM_eq_zero_of_not_isP _ _ _ (ne_of_lt hlj) hp]

theorem meas_entry (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (i j : Fin N) :
    Measurable fun b : UnipotentCoordinateIndex N r → RamanujanSelberg.Ad k => (M * yM N r (CoordinateFamilyEquiv k N r b)) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ =>
    (continuous_const.mul continuous_id).measurable.comp ((measurable_sliceMatrix_entry _ _).comp (CoordinateFamilyEquiv k N r).measurable)

theorem measurePreserving_sliceTranslation [IsCMField k] (g : GlobalChoices k) {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM : HasUnipotentSliceShape N r M) :
    MeasurePreserving (Tm M) (νX g N r) (νX g N r) := by
  haveI := g.hμ.1
  haveI : SigmaFinite g.μ := inferInstance
  have hCE : MeasurePreserving (CoordinateFamilyEquiv k N r) (Measure.pi fun _ => g.μ) (νX g N r) :=
    measurePreserving_sumPiEquivProdPi (fun _ => g.μ)
  set f := (CoordinateFamilyEquiv k N r).symm ∘ Tm M ∘ CoordinateFamilyEquiv k N r
  have hf : MeasurePreserving f (Measure.pi fun _ => g.μ) (Measure.pi fun _ => g.μ) := by
    refine shear_rank g.μ rk f ((CoordinateFamilyEquiv k N r).symm.measurable.comp ((measurable_sliceTranslation M).comp (CoordinateFamilyEquiv k N r).measurable)) ?_
    intro s b b' h
    simp only [f, Function.comp_apply, Tm, CEsymm_co]
    rw [← yM_CE_apply_pos b s, ← yM_CE_apply_pos b' s]
    have := dep hM hM (CoordinateFamilyEquiv k N r b) (CoordinateFamilyEquiv k N r b') (pos s).1 (pos s).2 (isCoordinatePosition_pos s).1 (fun _ _ _ => rfl)
      (fun l hl hlj => col_dep b b' s h l hl hlj)
    exact sub_left_inj.1 this
  have e : (Tm M : YCo k N r → YCo k N r) = CoordinateFamilyEquiv k N r ∘ f ∘ (CoordinateFamilyEquiv k N r).symm := by
    funext c
    simp [f]
  rw [e]
  exact hCE.comp (hf.comp (hCE.symm _))

end ArtinGaloisProofs.UnipotentTiling
