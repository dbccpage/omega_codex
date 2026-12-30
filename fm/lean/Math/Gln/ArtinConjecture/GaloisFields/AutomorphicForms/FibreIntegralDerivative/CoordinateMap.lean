import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.OpenDomain
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def U (z : X.H × X.H) : X.ι → ℂ := fun j => X.u z.1 z.2 1 j.1 j.2.1 j.2.2

theorem mat_U (z : X.H × X.H) (σ : X.Φ) : mat X (U X z) σ = X.u z.1 z.2 1 σ := by
  ext a b; rfl

theorem u_one (x x' : X.H) (σ : X.Φ) : X.u x x' 1 σ = hm (x' σ) * (hm (x σ))⁻¹ := by
  simp [Setup.u]

theorem du_one_eq (x x' : X.H) (w : X.H × X.H) (σ : X.Φ) : X.du x x' 1 w σ =
    hm (w.2 σ) * (hm (x σ))⁻¹ - hm (x' σ) * ((hm (x σ))⁻¹ * hm (w.1 σ) * (hm (x σ))⁻¹) := by
  simp [Setup.du, u_one, Matrix.mul_assoc]

section der
open scoped Matrix.Norms.Operator

def hmL : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ := LinearMap.toContinuousLinearMap
  { toFun := hm
    map_add' := fun x y => by
      ext a b; simp only [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_apply, Pi.add_apply, Matrix.add_apply]; push_cast; ring
    map_smul' := fun r x => by
      ext a b
      simp only [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.smul_apply,
        Complex.real_smul]
      push_cast; ring }

theorem hermitianMatrixLinear_apply (x : Fin N → Fin N → ℝ) : hmL x = hm x := rfl

def entryCLM (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def pr1 (σ : X.Φ) : X.H × X.H →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  hmL.comp ((ContinuousLinearMap.proj σ).comp (ContinuousLinearMap.fst ℝ X.H X.H))
def pr2 (σ : X.Φ) : X.H × X.H →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  hmL.comp ((ContinuousLinearMap.proj σ).comp (ContinuousLinearMap.snd ℝ X.H X.H))

theorem u_eq (σ : X.Φ) (a b : Fin N) :
    (fun z : X.H × X.H => X.u z.1 z.2 1 σ a b) = fun z => entryCLM a b (pr2 X σ z * Ring.inverse (pr1 X σ z)) := by
  funext z
  simp [u_one, pr1, pr2, hermitianMatrixLinear_apply, entryCLM, Matrix.nonsing_inv_eq_ringInverse]
  rfl

theorem u_hasFDeriv {z : X.H × X.H} (hz : z.1 ∈ X.cone) (σ : X.Φ) (a b : Fin N) :
    ∃ L : X.H × X.H →L[ℝ] ℂ, HasFDerivAt (fun z : X.H × X.H => X.u z.1 z.2 1 σ a b) L z ∧
      ∀ w, L w = X.du z.1 z.2 1 w σ a b := by
  have hu : IsUnit (pr1 X σ z) := (hz σ).isUnit
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  rw [IsUnit.unit_spec] at hinv
  have hB := hinv.comp z (pr1 X σ).hasFDerivAt
  have hAB := (pr2 X σ).hasFDerivAt.mul' hB
  have h2 := (entryCLM a b).hasFDerivAt.comp z hAB
  rw [u_eq]
  refine ⟨_, h2, fun w => ?_⟩
  have h1 : ((hu.unit⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = (hm (z.1 σ))⁻¹ := by
    rw [← Ring.inverse_unit, IsUnit.unit_spec, Matrix.nonsing_inv_eq_ringInverse]; rfl
  simp only [h1]
  change (hm (z.2 σ) * -((hm (z.1 σ))⁻¹ * hm (w.1 σ) * (hm (z.1 σ))⁻¹) + hm (w.2 σ) * Ring.inverse (hm (z.1 σ))) a b = _
  rw [du_one_eq, ← Matrix.nonsing_inv_eq_ringInverse]
  simp only [Matrix.mul_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_assoc]
  ring

theorem contDiffAt_u_entry {z : X.H × X.H} (hz : z.1 ∈ X.cone) (σ : X.Φ) (a b : Fin N) :
    ContDiffAt ℝ ⊤ (fun z : X.H × X.H => X.u z.1 z.2 1 σ a b) z := by
  have hu : IsUnit (pr1 X σ z) := (hz σ).isUnit
  have hinv := contDiffAt_ringInverse ℝ (n := ⊤) hu.unit
  rw [IsUnit.unit_spec] at hinv
  rw [u_eq]
  exact (entryCLM a b).contDiff.contDiffAt.comp z
    ((pr2 X σ).contDiff.contDiffAt.mul (hinv.comp z (pr1 X σ).contDiff.contDiffAt))

end der

theorem contDiffAt_coordinateMap {z : X.H × X.H} (hz : z.1 ∈ X.cone) : ContDiffAt ℝ ⊤ (U X) z :=
  contDiffAt_pi.2 fun j => contDiffAt_u_entry X hz j.1 j.2.1 j.2.2

theorem U_fderiv {z : X.H × X.H} (hz : z.1 ∈ X.cone) (w : X.H × X.H) :
    fderiv ℝ (U X) z w = fun j => X.du z.1 z.2 1 w j.1 j.2.1 j.2.2 := by
  choose L hL hLw using fun j : X.ι => u_hasFDeriv X hz j.1 j.2.1 j.2.2
  have h : HasFDerivAt (U X) (ContinuousLinearMap.pi L) z := hasFDerivAt_pi.2 hL
  rw [h.fderiv]
  funext j
  simp [hLw]

theorem det_pos_re {A : Matrix (Fin N) (Fin N) ℂ} (h : A.PosDef) : A.det = ((A.det.re : ℝ) : ℂ) ∧ 0 < A.det.re := by
  have h0 := h.det_pos
  rw [Complex.pos_iff] at h0
  exact ⟨Complex.ext (by simp) (by simp [h0.2]), h0.1⟩

theorem pd_U_eq_dete_div_dete {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) :
    pd X (U X z) = ((X.detProduct₂ z.2 / X.detProduct₂ z.1 : ℝ) : ℂ) := by
  simp only [pd, mat_U, u_one, Matrix.det_mul, Matrix.det_nonsing_inv, Setup.detProduct₂]
  rw [← Finset.prod_div_distrib]
  push_cast
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Ring.inverse_eq_inv', ← div_eq_mul_inv, ← (det_pos_re (hz.2 σ)).1, ← (det_pos_re (hz.1 σ)).1]

theorem coneDeterminant_pos {x : X.H} (hx : x ∈ X.cone) : 0 < X.detProduct₂ x :=
  Finset.prod_pos fun σ _ => (det_pos_re (hx σ)).2

theorem coordinateMap_mem_openDomain {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) : U X z ∈ Og X := by
  refine ⟨fun σ => ?_, ?_⟩
  · rw [mat_U, u_one, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (hz.2 σ).det_pos.ne' (inv_ne_zero (hz.1 σ).det_pos.ne')
  · rw [pd_U_eq_dete_div_dete X hz, Complex.ofReal_mem_slitPlane]
    exact div_pos (coneDeterminant_pos X hz.2) (coneDeterminant_pos X hz.1)

theorem Psi_U (s : ℂ) (b c : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) :
    Psi X s b c (U X z) = ArtinGalois.ConeSegmentHomotopy.kc X s z.1 z.2 * X.Q z.1 z.2 1 b c := by
  have hQ : DetNormalisedTensor X (U X z) = X.Q z.1 z.2 1 := by
    simp only [DetNormalisedTensor, Setup.Q, mat_U]
    rfl
  simp only [Psi, ArtinGalois.ConeSegmentHomotopy.kc, pd_U_eq_dete_div_dete X hz, mat_U, hQ]

end ArtinGaloisProofs.FiberIntegralDerivative
