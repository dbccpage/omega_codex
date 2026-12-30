import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuotientMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanGroupCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def ev (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : EE k →+* 𝕜 := (Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom

def MatrixPlacesRingHom (A : UniformInfinitePlaces k 𝕜 ι) : Matrix (Fin n) (Fin n) (EE k) →+* (ι → Matrix (Fin n) (Fin n) 𝕜) := Pi.ringHom fun i => (ev A i).mapMatrix

def MatrixOfComponents (A : UniformInfinitePlaces k 𝕜 ι) (Y : ι → Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) (EE k) := of fun a b => A.E.symm fun i => Y i a b

theorem matrix_components_apply (A : UniformInfinitePlaces k 𝕜 ι) (M : Matrix (Fin n) (Fin n) (EE k)) (i : ι) (a b : Fin n) : MatrixPlacesRingHom A M i a b = A.E (M a b) i := rfl

theorem Ph_Ps_eq_self (A : UniformInfinitePlaces k 𝕜 ι) (Y : ι → Matrix (Fin n) (Fin n) 𝕜) : MatrixPlacesRingHom A (MatrixOfComponents A Y) = Y := by
  funext i
  ext a b
  rw [matrix_components_apply]
  show A.E (A.E.symm fun i => Y i a b) i = Y i a b
  rw [RingEquiv.apply_symm_apply]

theorem matrixOfComponents_components (A : UniformInfinitePlaces k 𝕜 ι) (M : Matrix (Fin n) (Fin n) (EE k)) : MatrixOfComponents A (MatrixPlacesRingHom A M) = M := by
  refine Matrix.ext fun a b => ?_
  show A.E.symm (fun i => A.E (M a b) i) = M a b
  exact A.E.symm_apply_apply _

def MatrixPlaceRingEquiv (A : UniformInfinitePlaces k 𝕜 ι) : Matrix (Fin n) (Fin n) (EE k) ≃+* (ι → Matrix (Fin n) (Fin n) 𝕜) :=
  { toFun := MatrixPlacesRingHom A, invFun := MatrixOfComponents A, left_inv := matrixOfComponents_components A, right_inv := Ph_Ps_eq_self A, map_mul' := map_mul _, map_add' := map_add _ }

def GLPlaceMulEquiv (A : UniformInfinitePlaces k 𝕜 ι) : GL (Fin n) (EE k) ≃* (ι → GL (Fin n) 𝕜) := (Units.mapEquiv (MatrixPlaceRingEquiv A).toMulEquiv).trans MulEquiv.piUnits

theorem gP_eq_glPlaceMulEquiv (A : UniformInfinitePlaces k 𝕜 ι) : (gP A : GL (Fin n) (EE k) → ι → GL (Fin n) 𝕜) = fun x => GLPlaceMulEquiv (n := n) A x := by
  funext x i
  apply Units.ext
  rfl

theorem assembleComponents_eq (A : UniformInfinitePlaces k 𝕜 ι) : (gQ A : (ι → GL (Fin n) 𝕜) → GL (Fin n) (EE k)) = fun y => (GLPlaceMulEquiv (n := n) A).symm y := by
  funext y
  apply (GLPlaceMulEquiv A).injective
  rw [MulEquiv.apply_symm_apply]
  have h := Function.invFun_eq (f := (gP A : GL (Fin n) (EE k) → ι → GL (Fin n) 𝕜)) (b := y) ⟨(GLPlaceMulEquiv A).symm y, by rw [gP_eq_glPlaceMulEquiv]; exact MulEquiv.apply_symm_apply _ _⟩
  rw [gP_eq_glPlaceMulEquiv] at h
  exact h

theorem val_symm (A : UniformInfinitePlaces k 𝕜 ι) (y : ι → GL (Fin n) 𝕜) : ((GLPlaceMulEquiv A).symm y).val = MatrixOfComponents A fun i => (y i).val := rfl

theorem cont_val (A : UniformInfinitePlaces k 𝕜 ι) : Continuous fun y : ι → GL (Fin n) 𝕜 => ((GLPlaceMulEquiv A).symm y).val := by
  simp only [val_symm]
  refine continuous_matrix fun a b => A.conti.comp (continuous_pi fun i => ?_)
  exact (Units.continuous_val.comp (continuous_apply i)).matrix_elem a b

theorem main : ArchimedeanParameters.ArchimedeanGLProductIdentification := by
  intro k _ _ 𝕜 _ ι _ A n
  refine ⟨by rw [gP_eq_glPlaceMulEquiv]; exact (GLPlaceMulEquiv A).bijective, continuous_pi fun i => ?_, ?_, fun x => ⟨fun h i a b hab => ?_, fun h a b hab => ?_⟩⟩
  · have h1 : Continuous ((ev A i).mapMatrix : Matrix (Fin n) (Fin n) (EE k) →+* Matrix (Fin n) (Fin n) 𝕜) :=
      continuous_id.matrix_map ((continuous_apply i).comp A.cont)
    exact Continuous.units_map ((ev A i).mapMatrix : Matrix (Fin n) (Fin n) (EE k) →+* Matrix (Fin n) (Fin n) 𝕜).toMonoidHom h1
  · rw [assembleComponents_eq, Units.continuous_iff]
    refine ⟨cont_val A, ?_⟩
    have h2 : (fun y : ι → GL (Fin n) 𝕜 => (((GLPlaceMulEquiv A).symm y)⁻¹ : GL (Fin n) (EE k)).val) = fun y => ((GLPlaceMulEquiv A).symm y⁻¹).val := by
      funext y
      rw [map_inv]
    rw [h2]
    exact (cont_val A).comp continuous_inv
  · show A.E (x.val a b) i = _
    rw [h a b hab]
    split_ifs <;> simp
  · apply A.E.injective
    funext i
    have h1 : A.E (x.val a b) i = if a = b then 1 else 0 := h i a b hab
    rw [h1]
    split_ifs <;> simp

end GeneralLinearForms.Proofs₂.ArchimedeanGroupCoordinates
