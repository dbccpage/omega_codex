import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.Continuity
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem two_mul_delta_ne_zero_split : (2 : Q.x.K) * Q.dv ≠ 0 := by
  have e : (2 : Q.x.K) * Q.dv = algebraMap k Q.x.K (2 * G.δ) := by rw [map_mul, map_ofNat]; rfl
  rw [e]; exact (map_ne_zero _).2 (mul_ne_zero two_ne_zero G.δne)

theorem splitQuotientMeasure_haar' : Q.splitQuotientMeasure.IsAddHaarMeasure := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  unfold QS.splitQuotientMeasure
  refine Measure.IsAddHaarMeasure.smul Q.D.dx ?_ ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (two_mul_delta_ne_zero_split Q)) _)).ne'

section MP
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

theorem map_pi_deltaCoordShear (s : Fin (n - j) → Q.x.K) (μ : Measure Q.x.K) [μ.IsAddHaarMeasure] :
    (Measure.pi fun _ : QL.TYd n r (j - 1) => μ).map (fun y => shY H s y) = Measure.pi fun _ => μ := by
  have hm : Measurable (fun y : QL.TYd n r (j - 1) → Q.x.K => shY H s y - y) :=
    (by fun_prop : Continuous (fun y : QL.TYd n r (j - 1) → Q.x.K => shY H s y - y)).measurable
  have h := shear_pi μ (fun p : QL.TYd n r (j - 1) => j - r ≤ p.1.2.val) (fun y => shY H s y - y) hm
    (fun y p hp => by simp only [Pi.sub_apply, shY, dif_neg hp]; ring)
    (fun y y' hyy => by
      funext p
      simp only [Pi.sub_apply, shY]
      by_cases hp : j - r ≤ p.1.2.val
      · simp only [hp, dite_true, add_sub_cancel_left]
        congr 1
        exact hyy _ (by simp only [not_le]; omega)
      · simp only [hp, dite_false, add_zero, sub_self])
  convert h using 2
  funext y
  simp

theorem map_f2 (e : RowVectorPair Q n r j) :
    (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (muRest Q n r j)).map
        (fun p : UpperBlockParams Q n r j × FixedSectionParams Q n r j => (f2 Q H e p.2 p.1, p.2)) =
      ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (muRest Q n r j) := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have hm : Measurable (fun p : FixedSectionParams Q n r j × UpperBlockParams Q n r j => f2 Q H e p.1 p.2) :=
    (by unfold f2; fun_prop : Continuous (fun p : FixedSectionParams Q n r j × UpperBlockParams Q n r j => f2 Q H e p.1 p.2)).measurable
  have h := map_prod_skew_left_eq_smul ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)) (muRest Q n r j)
    (fun R P => f2 Q H e R P) hm 1 (fun R => by
      have e1 : f2 Q H e R = Prod.map (fun y => shY H (sV H e.1 R.1.2) y)
          (fun ρ => ρ + (sV H e.1 R.1.2 + e.2 ᵥ* (uniM H R.1.1).val)) := rfl
      rw [e1, ← one_mul (1 : ℝ≥0∞)]
      exact prodMap_smul _ _ _ _ (by fun_prop : Continuous (fun y => shY H (sV H e.1 R.1.2) y)).measurable
        (by fun_prop : Continuous (fun ρ : Fin (n - j) → Q.x.K => ρ + (sV H e.1 R.1.2 + e.2 ᵥ* (uniM H R.1.1).val))).measurable
        1 1 (by rw [one_smul]; exact map_pi_deltaCoordShear Q H _ _) (by rw [one_smul]; exact transl_map _ _))
  rw [one_smul] at h
  exact h

theorem secondRowVector_eq (ξ y : Fin r → Q.x.K) (t : Fin (n - j) → Q.x.K) (g : Q.x.G r) :
    y2F (Q := Q) ξ y t ᵥ* g.val = ξ ᵥ* (-g).val + y2F (Q := Q) 0 y t ᵥ* g.val := by
  have h : y2F (Q := Q) ξ y t = y2F (Q := Q) 0 y t - ξ := by funext c; simp only [y2F, Pi.sub_apply, Pi.zero_apply]; ring
  rw [h, Matrix.sub_vecMul, Units.val_neg, Matrix.vecMul_neg]
  abel

theorem map_f1 (g₂ : Q.x.G r) (e : RowVectorPair Q n r j) :
    (muCore Q n r j Q.D.dx).map (fun c : BlockSectionParams Q n r j => (f1 Q H g₂ e c.2 c.1, c.2)) =
      ENNReal.ofReal ‖(-g₂).val.det‖⁻¹ • muCore Q n r j Q.D.dx := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have hm : Measurable (fun p : (UpperBlockParams Q n r j × FixedSectionParams Q n r j) × LowerBlockParams Q r j => f1 Q H g₂ e p.1 p.2) :=
    (cont_f1 H g₂).measurable.comp (measurable_const.prodMk measurable_id)
  refine map_prod_skew_left_eq_smul _ _ (fun Y P => f1 Q H g₂ e Y P) hm _ (fun Y => ?_)
  have e1 : f1 Q H g₂ e Y = Prod.map (fun X => X + (fun q => -(colY H Y.1.1 q.1 * e.1 q.2)))
      (fun ξ => ξ ᵥ* (-g₂).val + y2F (Q := Q) 0 e.1 e.2 ᵥ* g₂.val) := by
    funext P
    simp only [f1, Prod.map]
    rw [secondRowVector_eq]
  rw [e1, ← one_mul (ENNReal.ofReal ‖(-g₂).val.det‖⁻¹)]
  exact prodMap_smul _ _ _ _ (by fun_prop : Continuous (fun X : Fin (j - 1 - r) × Fin r → Q.x.K =>
      X + (fun q => -(colY H Y.1.1 q.1 * e.1 q.2)))).measurable
    (Continuous.add (Continuous.matrix_vecMul continuous_id continuous_const) continuous_const).measurable
    1 _ (by rw [one_smul]; exact transl_map _ _) (affine_map _ _ _)

end MP
end ArtinGaloisProofs.StepLeftSideReduction
