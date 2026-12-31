import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.FormalGroupLaw.TwoPointThetaFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
open MvPowerSeries
open ProP.Count (Mat)
open ProP.Comparison (HasTaylor BoundedBy IsTangent ThetaSystem)
open ProP.Comparison.Model (along map_along map_pderiv constantCoeff_pderiv)

variable {ι : ℂ ≃+* ℂ_[2]} {g k : ℕ} {Ω : Mat g ℂ} {f : (Fin (g + g) → ℂ) → ℂ} (M : Model ι Ω) (j : Fin g)

def frameDeriv (f : (Fin (g + g) → ℂ) → ℂ) (x : Fin (g + g) → ℂ) : ℂ := fderiv ℂ f x (frameMap M (Pi.single j 1))

theorem hasTaylor_frameDeriv (hf : f ∈ ofDegree Ω k) :
    HasTaylor (fun z => frameDeriv M j f (frameMap M z)) (pderiv j (frameGerm M.per f)) :=
  ((hasTaylor_frameMap M hf).hasTaylor_pderiv j).congr <| .of_forall fun z => by
    rw [MumfordTateTateForms.partialDerivAt, fderiv_fun_comp z (hf.1 _).differentiableAt (frameMap M).differentiableAt, (frameMap M).fderiv]
    rfl

theorem norm_frameDeriv_le (S : HasSeries M) (hf : f ∈ ofDegree Ω k) (bf : SupLE ι 1 f) :
    ‖ι (frameDeriv M j f 0)‖ ≤ 1 := by
  have N := M.isNormalised
  have inv : constantCoeff (pderiv j M.system.inv) = 0 := by
    simpa [N.value, N.deriv] using congrArg (fun P => constantCoeff (pderiv j P)) N.form_mul_inv
  have linear (P) : coeff (.single j 1) (N.isTangent.expand P) = constantCoeff (pderiv j P) := by
    rw [← constantCoeff_pderiv, IsTangent.pderiv_expand]
    simp [IsTangent.constantCoeff_expand, constantCoeff_pderiv, N.isTangent.isTangent_inverse.coeff_eq]
  have h := S.boundedBy k 1 f hf bf (.single j 1)
  rw [quotient_pow_eq, linear] at h
  simpa [inv, ← map_pderiv, (hasTaylor_frameDeriv M j hf).constantCoeff_eq] using h

def cube (x y w : Fin (g + g) → ℂ) : ℂ :=
  M.form none (x - y) * (M.form none (x + y + w) * M.form none (x - w) * M.form none (y - w))

theorem form_sub_comm (x y) : M.form none (x - y) = M.form none (y - x) := neg_sub y x ▸ M.parameters.even _

theorem cube_rotate (x y w) : cube M x y w = cube M y w x := by
  rw [cube, cube, add_rotate x, form_sub_comm M y x, form_sub_comm M w x]
  ring

theorem cube_mem (x y) : cube M x y ∈ ofDegree Ω 3 := by
  convert Submodule.smul_mem _ (M.form none (x - y)) (prod_translates_mem _ ![x + y, -x, -y]
    (fun _ => M.form_mem none) (by simp [Fin.sum_univ_three])) using 1
  funext w
  simp [cube, Fin.prod_univ_three, ← sub_eq_add_neg, form_sub_comm M w, add_comm w (x + y)]

theorem isIntegralPair_frameDeriv_cube (H : HasCoordinates ι Ω) (S : HasSeries M) :
    IsIntegralPair ι Ω 3 fun x y => frameDeriv M j (cube M x y) 0 := by
  obtain ⟨n, a, t, e, he, sum⟩ := H.interpolation 3 3 (by decide)
  have split (x y) :
      frameDeriv M j (cube M x y) 0 = ∑ i, frameDeriv M j (e i) 0 * cube M x y (labelPoint a (t i)) := by
    have d := HasFDerivAt.sum (u := .univ) fun i _ =>
      ((he i).1.1 0).differentiableAt.hasFDerivAt.const_smul (cube M x y (labelPoint a (t i)))
    rw [sum _ (cube_mem M x y)] at d
    simp [frameDeriv, d.fderiv, mul_comm]
  have mem (x y : Fin n → _) : (fun w => ∑ i, frameDeriv M j (e i) 0 * cube M (x i) (y i) w) ∈ ofDegree Ω 3 := by
    rw [← Finset.sum_fn]
    exact sum_mem fun i _ => (ofDegree Ω 3).smul_mem _ (cube_mem M (x i) (y i))
  refine ⟨fun y => ?_, fun x => ?_, fun x y => norm_frameDeriv_le M j S (cube_mem M _ _) fun w => ?_⟩
  · convert mem (fun _ => y) fun i => labelPoint a (t i) using 2 with x
    simp only [split, cube_rotate M x]
  · convert mem (fun i => labelPoint a (t i)) fun _ => x using 2 with y
    simp only [split, cube_rotate M _ x y]
  · have b : SupLE ι 1 (M.form none) := M.parameters.integral none
    simpa [cube] using norm_mul_le_of_le (b (x - y))
      (norm_mul_le_of_le (norm_mul_le_of_le (b (x + y + w)) (b (x - w))) (b (y - w)))

theorem frameDeriv_cube (x y) : letI ϑ := M.form none
    frameDeriv M j (cube M x y) 0 = ϑ (x - y) * (frameDeriv M j ϑ (x + y) * ϑ x * ϑ y -
      ϑ (x + y) * frameDeriv M j ϑ x * ϑ y - ϑ (x + y) * ϑ x * frameDeriv M j ϑ y) := by
  have d (x) := ((M.form_mem none).1 x).differentiableAt.hasFDerivAt
  have i := hasFDerivAt_id (𝕜 := ℂ) (0 : Fin (g + g) → ℂ)
  have h : HasFDerivAt (cube M x y) _ 0 := ((((d _).comp 0 (i.const_add (x + y))).mul
    ((d _).comp 0 (i.const_sub x))).mul ((d _).comp 0 (i.const_sub y))).const_mul (M.form none (x - y))
  simp [frameDeriv, h.fderiv]
  ring

theorem boundedBy_coboundary_mul (H : HasCoordinates ι Ω) (S : HasSeries M) : letI ζ := M.system.zeta j
    BoundedBy 1 (M.isNormalised.isTangent.expandPair (along 1 1 ζ - along 1 0 ζ - along 0 1 ζ) *
      M.law.parallelogram) := by
  have t := hasPairGerm_along M (hasTaylor_frameMap M (M.form_mem none))
  have d := hasPairGerm_along M (hasTaylor_frameDeriv M j (M.form_mem none))
  have germ := (t 1 (-1)).mul (((((d 1 1).mul (t 1 0)).mul (t 0 1)).sub (((t 1 1).mul (d 1 0)).mul (t 0 1))).sub
    (((t 1 1).mul (t 1 0)).mul (d 0 1)))
  convert ((isIntegralPair_frameDeriv_cube M j H S).series H S
    (germ.congr (.of_forall fun z => by simp [frameDeriv_cube, sub_eq_add_neg]))).1 using 1
  refine (map_mul ..).symm.trans (congrArg M.isNormalised.isTangent.expandPair ?_)
  have inv (a b) := congrArg (along a b) M.isNormalised.form_mul_inv
  simp only [ThetaSystem.zeta, ThetaSystem.parallelogram, map_mul, map_sub, map_one, map_along, map_pderiv,
    ← system_form] at inv ⊢
  have := inv 1 1
  have := inv 1 0
  have := inv 0 1
  grobner

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
