import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.RayFormExteriorDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

lemma contDiffOn_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {n : Type} [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) s := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => h _ _)

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def hmL (σ : X.Φ) (a c : Fin N) : X.H →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun x => hm (x σ) a c
    map_add' := fun x y => by simp [hmR_add]
    map_smul' := fun r x => by simp [hmR_smul] }

lemma hermitianEntryLinear_apply (σ : X.Φ) (a c : Fin N) (x : X.H) : hmL X σ a c x = hm (x σ) a c := rfl

lemma contDiffOn_inv_hermitianMatrix (σ : X.Φ) (a c : Fin N) : ContDiffOn ℝ ∞ (fun x : X.H => (hm (x σ))⁻¹ a c) X.cone := by
  have hdet : ContDiffOn ℝ ∞ (fun x : X.H => (hm (x σ)).det) X.cone :=
    contDiffOn_det _ fun i j => (hmL X σ i j).contDiff.contDiffOn
  have hadj : ContDiffOn ℝ ∞ (fun x : X.H => ((hm (x σ)).updateRow c (Pi.single a 1)).det) X.cone := by
    refine contDiffOn_det _ fun i j => ?_
    simp only [Matrix.updateRow_apply]
    by_cases h : i = c
    · simp only [h, if_true]; exact contDiffOn_const
    · simp only [h, if_false]; exact (hmL X σ i j).contDiff.contDiffOn
  refine (hdet.inv fun x hx => (hx σ).det_pos.ne').mul hadj |>.congr fun x hx => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rfl

def inverseEntryDeriv (x : X.H) (σ : X.Φ) (a c : Fin N) : X.H →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun w => -((hm (x σ))⁻¹ * hm (w σ) * (hm (x σ))⁻¹) a c
    map_add' := fun w w' => by simp [hmR_add, Matrix.mul_add, Matrix.add_mul]; ring
    map_smul' := fun r w => by simp [hmR_smul] }

lemma inv_hasFDeriv {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) (a c : Fin N) :
    HasFDerivAt (fun x : X.H => (hm (x σ))⁻¹ a c) (inverseEntryDeriv X x σ a c) x := by
  have hop := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have hd : ∀ d e, DifferentiableAt ℝ (fun x : X.H => (hm (x σ))⁻¹ d e) x := fun d e =>
    ((contDiffOn_inv_hermitianMatrix X σ d e).contDiffAt (hop.mem_nhds hx)).differentiableAt (by simp)
  refine (hd a c).hasFDerivAt.congr_fderiv ?_
  ext w
  set P := hm (x σ)
  set Y := P⁻¹
  set Wm := hm (w σ)
  set DY : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun d e => fderiv ℝ (fun x : X.H => (hm (x σ))⁻¹ d e) x w
  have hent : ∀ a' c', (Wm * Y + P * DY) a' c' = 0 := by
    intro a' c'
    have hs : HasFDerivAt (fun z : X.H => ∑ d, hm (z σ) a' d * (hm (z σ))⁻¹ d c')
        (∑ d, (hm (x σ) a' d • fderiv ℝ (fun z : X.H => (hm (z σ))⁻¹ d c') x +
          (hm (x σ))⁻¹ d c' • hmL X σ a' d)) x :=
      HasFDerivAt.fun_sum fun d _ => ((hmL X σ a' d).hasFDerivAt).mul (hd d c').hasFDerivAt
    have hc : HasFDerivAt (fun z : X.H => ∑ d, hm (z σ) a' d * (hm (z σ))⁻¹ d c') (0 : X.H →L[ℝ] ℂ) x := by
      refine (hasFDerivAt_const ((1 : Matrix (Fin N) (Fin N) ℂ) a' c') x).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hx] with z hz
      have hu : IsUnit (hm (z σ)).det := isUnit_iff_ne_zero.2 (hz σ).det_pos.ne'
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu]
    have := congrArg (fun L : X.H →L[ℝ] ℂ => L w) (hs.unique hc)
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hermitianEntryLinear_apply, ContinuousLinearMap.zero_apply] at this
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [DY, Matrix.of_apply, Wm, Y, P]
    ring
  have hE : Wm * Y + P * DY = 0 := Matrix.ext hent
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 (hx σ).det_pos.ne'
  have hDY : DY = -(Y * Wm * Y) := by
    have h1 : DY = Y * (P * DY) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [h1, eq_neg_of_add_eq_zero_right hE]
    simp [Matrix.mul_assoc]
  have := congrFun (congrFun hDY a) c
  simp only [DY, Matrix.of_apply] at this
  rw [this]
  rfl

end ArtinGaloisProofs.RayFormClosedness
