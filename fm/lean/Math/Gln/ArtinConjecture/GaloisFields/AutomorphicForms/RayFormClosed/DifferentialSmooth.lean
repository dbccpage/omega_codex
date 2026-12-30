import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.InverseMatrixDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

section gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

def evG : (E [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin n → Fin (Module.finrank ℝ E)) → ℂ) where
  toFun f k := f (fun i => Module.finBasis ℝ E (k i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_formEvaluation_eq_bot : LinearMap.ker (evG (E := E) (n := n)) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun f hf => ?_
  have h : f.toContinuousMultilinearMap.toMultilinearMap = 0 :=
    Module.Basis.ext_multilinear (fun _ => Module.finBasis ℝ E) fun k => by
      have := congrFun hf k
      simpa [evG] using this
  refine ContinuousAlternatingMap.ext fun u => ?_
  have := congrArg (fun F : MultilinearMap ℝ (fun _ : Fin n => E) ℂ => F u) h
  simpa using this

lemma contDiffOn_of_forall_eval (f : E → E [⋀^Fin n]→L[ℝ] ℂ) {s : Set E} (h : ∀ W, ContDiffOn ℝ ∞ (fun p => f p W) s) :
    ContDiffOn ℝ ∞ f s := by
  obtain ⟨g, hg⟩ := (evG (E := E) (n := n)).exists_leftInverse_of_injective ker_formEvaluation_eq_bot
  let gc := LinearMap.toContinuousLinearMap g
  have e1 : f = fun p => gc (evG (f p)) := by
    funext p
    exact (LinearMap.congr_fun hg _).symm
  rw [e1]
  exact gc.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun k => h _)

end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def formOnPairs (p : X.H × X.H) : X.ι → X.ι → ℂ := fm X p.1 p.2

lemma formOnPairs_apply (p : X.H × X.H) (i j : X.ι) : formOnPairs X p i j =
    if i.1 = j.1 then hm (p.2 i.1) i.2.2 j.2.2 * (hm (p.1 i.1))⁻¹ j.2.1 i.2.1 else 0 := rfl

def dformLinear (p : X.H × X.H) : (X.H × X.H) →L[ℝ] (X.ι → X.ι → ℂ) := LinearMap.toContinuousLinearMap
  { toFun := X.formDerivative p.1 p.2
    map_add' := fun w w' => by
      funext i j
      simp only [Setup.formDerivative, Pi.add_apply, Prod.fst_add, Prod.snd_add, hmR_add]
      split_ifs
      · simp [Matrix.mul_add, Matrix.add_mul]; ring
      · simp
    map_smul' := fun r w => by
      funext i j
      simp only [Setup.formDerivative, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, hmR_smul, RingHom.id_apply]
      split_ifs
      · simp [Matrix.mul_smul, Matrix.smul_mul]; ring
      · simp }

lemma dformLinear_apply (p w : X.H × X.H) : dformLinear X p w = X.formDerivative p.1 p.2 w := rfl

abbrev O2 : Set (X.H × X.H) := X.cone ×ˢ X.cone

lemma isOpen_pairDomain : IsOpen (O2 X) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)

lemma hasFDerivAt_formOnPairs {p : X.H × X.H} (hp : p.1 ∈ X.cone) : HasFDerivAt (formOnPairs X) (dformLinear X p) p := by
  rw [hasFDerivAt_pi']; intro i
  rw [hasFDerivAt_pi']; intro j
  by_cases h : i.1 = j.1
  · have h1 : HasFDerivAt (fun q : X.H × X.H => hm (q.2 i.1) i.2.2 j.2.2)
        ((hmL X i.1 i.2.2 j.2.2).comp (ContinuousLinearMap.snd ℝ X.H X.H)) p := by
      have h0 := ((hmL X i.1 i.2.2 j.2.2).comp (ContinuousLinearMap.snd ℝ X.H X.H)).hasFDerivAt (x := p)
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => rfl)
    have h2 : HasFDerivAt (fun q : X.H × X.H => (hm (q.1 i.1))⁻¹ j.2.1 i.2.1)
        ((inverseEntryDeriv X p.1 i.1 j.2.1 i.2.1).comp (ContinuousLinearMap.fst ℝ X.H X.H)) p :=
      (inv_hasFDeriv X hp _ _ _).comp p hasFDerivAt_fst
    have e : (fun q => formOnPairs X q i j) = fun q : X.H × X.H => hm (q.2 i.1) i.2.2 j.2.2 * (hm (q.1 i.1))⁻¹ j.2.1 i.2.1 :=
      funext fun q => by rw [formOnPairs_apply, if_pos h]
    simp only [e]
    refine (h1.mul h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.proj_apply, dformLinear_apply, Setup.formDerivative, if_pos h, hermitianEntryLinear_apply, inverseEntryDeriv, smul_eq_mul]
    simp [LinearMap.coe_toContinuousLinearMap', inverseEntryDeriv]
    ring
  · have e : (fun q => formOnPairs X q i j) = fun _ => (0 : ℂ) := funext fun q => by rw [formOnPairs_apply, if_neg h]
    simp only [e]
    refine (hasFDerivAt_const (0 : ℂ) p).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp [dformLinear_apply, Setup.formDerivative, h]

lemma contDiffOn_inv_hermitianMatrix_fst (σ : X.Φ) (a c : Fin N) : ContDiffOn ℝ ∞ (fun q : X.H × X.H => (hm (q.1 σ))⁻¹ a c) (O2 X) :=
  (contDiffOn_inv_hermitianMatrix X σ a c).comp contDiff_fst.contDiffOn fun q hq => hq.1

lemma contDiffOn_formOnPairs : ContDiffOn ℝ ∞ (formOnPairs X) (O2 X) := by
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [formOnPairs_apply]
  split_ifs
  · exact ((hmL X _ _ _).comp (ContinuousLinearMap.snd ℝ X.H X.H)).contDiff.contDiffOn.mul (contDiffOn_inv_hermitianMatrix_fst X _ _ _)
  · exact contDiffOn_const

lemma contDiffOn_dform (w : X.H × X.H) (i j : X.ι) : ContDiffOn ℝ ∞ (fun q : X.H × X.H => X.formDerivative q.1 q.2 w i j) (O2 X) := by
  simp only [Setup.formDerivative]
  split_ifs
  · refine (contDiffOn_const.mul (contDiffOn_inv_hermitianMatrix_fst X _ _ _)).sub ?_
    refine ((hmL X _ _ _).comp (ContinuousLinearMap.snd ℝ X.H X.H)).contDiff.contDiffOn.mul ?_
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (contDiffOn_inv_hermitianMatrix_fst X _ _ _).mul contDiffOn_const).mul (contDiffOn_inv_hermitianMatrix_fst X _ _ _)
  · exact contDiffOn_const

end ArtinGaloisProofs.RayFormClosedness
