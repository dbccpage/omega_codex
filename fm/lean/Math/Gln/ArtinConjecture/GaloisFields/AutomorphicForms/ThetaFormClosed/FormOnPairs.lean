import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.ExteriorDerivative
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizTheta
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness

section form
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def hmL : (Fin N → Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := hm
  map_add' x y := by
    ext a b
    simp only [hm, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    push_cast
    ring
  map_smul' c x := by
    ext a b
    simp only [hm, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply]
    push_cast
    ring

def matrixEntryRealLinear (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ where
  toFun M := M a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def HermitianComponentMap (σ : X.Φ) : X.H →L[ℝ] Matrix (Fin N) (Fin N) ℂ := LinearMap.toContinuousLinearMap (hmL.comp (LinearMap.proj σ))
def MatrixEntryMap (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (matrixEntryRealLinear a b)

theorem hermitianComponentMap_apply (σ : X.Φ) (x : X.H) : HermitianComponentMap X σ x = hm (x σ) := rfl
theorem En_apply_eq_entry (a b : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) : MatrixEntryMap a b M = M a b := rfl

def fF (p : X.H × X.H) : X.ι → X.ι → ℂ := fun i j => X.form p.1 p.2 i j

theorem exists_hasFDerivAt_hm_inv_apply {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) (a b : Fin N) :
    ∃ D : X.H →L[ℝ] ℂ, HasFDerivAt (fun y : X.H => (hm (y σ))⁻¹ a b) D x ∧
      (∀ v, D v = -((hm (x σ))⁻¹ * hm (v σ) * (hm (x σ))⁻¹) a b) ∧
      ContDiffAt ℝ ∞ (fun y : X.H => (hm (y σ))⁻¹ a b) x := by
  let U : (Matrix (Fin N) (Fin N) ℂ)ˣ := (hx σ).isUnit.unit
  have hU : (↑U⁻¹ : Matrix (Fin N) (Fin N) ℂ) = (hm (x σ))⁻¹ := by rw [Matrix.coe_units_inv, IsUnit.unit_spec]
  have hU' : (↑U : Matrix (Fin N) (Fin N) ℂ) = hm (x σ) := IsUnit.unit_spec _
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  have h2 : HasFDerivAt (fun y : X.H => hm (y σ)) (HermitianComponentMap X σ) x := (HermitianComponentMap X σ).hasFDerivAt
  rw [hU'] at h1
  have h3 := (MatrixEntryMap a b).hasFDerivAt.comp x (h1.comp x h2)
  have hf : (fun y : X.H => (hm (y σ))⁻¹ a b) = (MatrixEntryMap a b) ∘ Ring.inverse ∘ fun y : X.H => hm (y σ) := by
    funext y; simp only [Function.comp_apply, En_apply_eq_entry, Matrix.nonsing_inv_eq_ringInverse]
  refine ⟨_, hf ▸ h3, fun v => ?_, ?_⟩
  · show MatrixEntryMap a b (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin N) (Fin N) ℂ) ↑U⁻¹ ↑U⁻¹ (HermitianComponentMap X σ v))) = _
    rw [ContinuousLinearMap.mulLeftRight_apply, hU, hermitianComponentMap_apply, En_apply_eq_entry]
    rfl
  · have h5 := contDiffAt_ringInverse ℝ (n := ∞) U
    rw [hU'] at h5
    have h4 : ContDiffAt ℝ ∞ (fun y : X.H => hm (y σ)) x := (HermitianComponentMap X σ).contDiff.contDiffAt
    rw [hf]
    exact (MatrixEntryMap a b).contDiff.contDiffAt.comp x (h5.comp x h4)

theorem exists_hasFDerivAt_fF_entry {p : X.H × X.H} (hp : p ∈ X.cone ×ˢ X.cone) (i j : X.ι) :
    ∃ D : (X.H × X.H) →L[ℝ] ℂ, HasFDerivAt (fun q => fF X q i j) D p ∧ (∀ w, D w = X.formDerivative p.1 p.2 w i j) ∧
      ContDiffAt ℝ ∞ (fun q => fF X q i j) p := by
  by_cases hij : i.1 = j.1
  · obtain ⟨D, hD, hDv, hC⟩ := exists_hasFDerivAt_hm_inv_apply X hp.1 i.1 j.2.1 i.2.1
    have hA : HasFDerivAt (fun q : X.H × X.H => hm (q.2 i.1) i.2.2 j.2.2)
        ((MatrixEntryMap i.2.2 j.2.2).comp ((HermitianComponentMap X i.1).comp (ContinuousLinearMap.snd ℝ X.H X.H))) p :=
      ((MatrixEntryMap i.2.2 j.2.2).comp ((HermitianComponentMap X i.1).comp (ContinuousLinearMap.snd ℝ X.H X.H))).hasFDerivAt
    have hB : HasFDerivAt (fun q : X.H × X.H => (hm (q.1 i.1))⁻¹ j.2.1 i.2.1)
        (D.comp (ContinuousLinearMap.fst ℝ X.H X.H)) p :=
      hD.comp p hasFDerivAt_fst
    have he : (fun q => fF X q i j) = fun q : X.H × X.H => hm (q.2 i.1) i.2.2 j.2.2 * (hm (q.1 i.1))⁻¹ j.2.1 i.2.1 := by
      funext q; simp [fF, Setup.form, hij]
    rw [he]
    refine ⟨_, hA.mul hB, fun w => ?_, ?_⟩
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        En_apply_eq_entry, hermitianComponentMap_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hDv, Setup.formDerivative, if_pos hij,
        smul_eq_mul, Matrix.neg_apply]
      ring
    · have hA' : ContDiffAt ℝ ∞ (fun q : X.H × X.H => hm (q.2 i.1) i.2.2 j.2.2) p :=
        ((MatrixEntryMap i.2.2 j.2.2).comp ((HermitianComponentMap X i.1).comp (ContinuousLinearMap.snd ℝ X.H X.H))).contDiff.contDiffAt
      have hB' : ContDiffAt ℝ ∞ (fun q : X.H × X.H => (hm (q.1 i.1))⁻¹ j.2.1 i.2.1) p :=
        hC.comp p contDiffAt_fst
      exact hA'.mul hB'
  · have he : (fun q => fF X q i j) = fun _ => 0 := by funext q; simp [fF, Setup.form, hij]
    rw [he]
    exact ⟨0, hasFDerivAt_const _ _, fun w => by simp [Setup.formDerivative, hij], contDiffAt_const⟩

theorem exists_hasFDerivAt_fF {p : X.H × X.H} (hp : p ∈ X.cone ×ˢ X.cone) :
    ∃ D : (X.H × X.H) →L[ℝ] (X.ι → X.ι → ℂ), HasFDerivAt (fF X) D p ∧ ∀ w, D w = X.formDerivative p.1 p.2 w := by
  choose D hD hDv _ using fun i j => exists_hasFDerivAt_fF_entry X hp i j
  refine ⟨ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => D i j, ?_, fun w => ?_⟩
  · exact (hasFDerivAt_pi (φ := fun i q => fF X q i)).2 fun i => (hasFDerivAt_pi (φ := fun j q => fF X q i j)).2 fun j => hD i j
  · funext i j; simp [hDv]

theorem contDiffOn_fF : ContDiffOn ℝ ∞ (fF X) (X.cone ×ˢ X.cone) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  obtain ⟨_, _, _, h⟩ := exists_hasFDerivAt_fF_entry X hp i j
  exact h

theorem isOpen_cone_prod_cone : IsOpen (X.cone ×ˢ X.cone) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)

theorem fderiv_fF_eq_dform {p : X.H × X.H} (hp : p ∈ X.cone ×ˢ X.cone) (w : X.H × X.H) :
    fderiv ℝ (fF X) p w = X.formDerivative p.1 p.2 w := by
  obtain ⟨D, hD, hDv⟩ := exists_hasFDerivAt_fF X hp
  rw [hD.fderiv, hDv]

theorem dform_smooth (w : X.H × X.H) : ContDiffOn ℝ ∞ (fun p : X.H × X.H => X.formDerivative p.1 p.2 w) (X.cone ×ˢ X.cone) := by
  have h := ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_cone_prod_cone X)).1 (contDiffOn_fF X)).2
  exact (h.clm_apply contDiffOn_const).congr fun p hp => (fderiv_fF_eq_dform X hp w).symm
end form
end ArtinGaloisProofs.OmegaLeibnizTheta
