import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SegmentHomotopy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.SummandRightEquivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

section gen
variable {R M M' V ι κ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup V] [Module R V]

def fixLeftPullback (A : M [⋀^(ι ⊕ κ)]→ₗ[R] V) (U : ι → M) (L : M' →ₗ[R] M) : M' [⋀^κ]→ₗ[R] V :=
  { ((A.toMultilinearMap.currySum U).compLinearMap fun _ => L) with
    map_eq_zero_of_eq' := fun h i j hij hne => by
      change A (Sum.elim U fun k => L (h k)) = 0
      exact A.map_eq_zero_of_eq _ (i := Sum.inr i) (j := Sum.inr j) (by simp [hij]) (by simpa using hne) }

theorem fixLeftPullback_apply (A : M [⋀^(ι ⊕ κ)]→ₗ[R] V) (U : ι → M) (L : M' →ₗ[R] M) (h : κ → M') :
    fixLeftPullback A U L h = A (Sum.elim U fun k => L (h k)) := rfl

def fixRightPullback (A : M [⋀^(ι ⊕ κ)]→ₗ[R] V) (U : κ → M) (L : M' →ₗ[R] M) : M' [⋀^ι]→ₗ[R] V :=
  fixLeftPullback (A.domDomCongr (Equiv.sumComm ι κ)) U L

theorem fixRightPullback_apply (A : M [⋀^(ι ⊕ κ)]→ₗ[R] V) (U : κ → M) (L : M' →ₗ[R] M) (h : ι → M') :
    fixRightPullback A U L h = A (Sum.elim (fun k => L (h k)) U) := by
  simp only [fixRightPullback, fixLeftPullback_apply, AlternatingMap.domDomCongr_apply]
  congr 1; funext k; cases k <;> rfl
end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def duL (x x' : X.H) : (X.H × X.H) →ₗ[ℝ] (X.ι → ℂ) where
  toFun w j := X.du x x' 1 w j.1 j.2.1 j.2.2
  map_add' v w := by
    funext j
    simp only [Setup.du, Prod.fst_add, Prod.snd_add, Pi.add_apply, ArtinGaloisProofs.z6quo.hermitianMatrix_add₆, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_apply, Matrix.add_apply]
    ring
  map_smul' c v := by
    funext j
    simp only [Setup.du, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul]
    ring

theorem duLinear_apply (x x' : X.H) (w : X.H × X.H) (j : X.ι) : duL X x x' w j = X.du x x' 1 w j.1 j.2.1 j.2.2 := rfl

def detDuMultilinear (x x' : X.H) : MultilinearMap ℝ (fun _ : X.ι => X.H × X.H) ℂ :=
  ((Matrix.detRowAlternating : (X.ι → ℂ) [⋀^X.ι]→ₗ[ℂ] ℂ).toMultilinearMap.restrictScalars ℝ).compLinearMap
    (fun _ => duL X x x')

theorem detDuMultilinear_apply (x x' : X.H) (w : X.ι → X.H × X.H) :
    detDuMultilinear X x x' w = (Matrix.of fun i j : X.ι => X.du x x' 1 (w i) j.1 j.2.1 j.2.2).det := rfl

variable {m : ℕ}

def omM (Q : Matrix X.δ X.δ ℂ) (om : (X.H × X.H) [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) :
    MultilinearMap ℝ (fun _ : Fin m => X.H × X.H) (X.δ → ℂ) :=
  ((Matrix.mulVecLin Q).restrictScalars ℝ).compMultilinearMap om.toAlternatingMap.toMultilinearMap

theorem mulVecFormMultilinear_apply (Q : Matrix X.δ X.δ ℂ) (om : (X.H × X.H) [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) (w : Fin m → X.H × X.H) :
    omM X Q om w = Q *ᵥ om w := rfl

def scal (g : MultilinearMap ℝ (fun _ : Fin m => X.H × X.H) (X.δ → ℂ)) :
    ℂ →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin m => X.H × X.H) (X.δ → ℂ) where
  toFun c := c • g
  map_add' a b := add_smul a b g
  map_smul' r c := by
    ext w
    simp only [_root_.smul_apply, RingHom.id_apply]
    exact congrFun (smul_assoc r c (g w)) _

def FibreIntegrandMultilinear (x x' : X.H) (Q : Matrix X.δ X.δ ℂ) (om : (X.H × X.H) [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) :
    MultilinearMap ℝ (fun _ : X.ι ⊕ Fin m => X.H × X.H) (X.δ → ℂ) :=
  ((scal X (omM X Q om)).compMultilinearMap (detDuMultilinear X x x')).uncurrySum

theorem fibreIntegrandMultilinear_apply (x x' : X.H) (Q : Matrix X.δ X.δ ℂ) (om : (X.H × X.H) [⋀^Fin m]→L[ℝ] (X.δ → ℂ))
    (W : X.ι ⊕ Fin m → X.H × X.H) :
    FibreIntegrandMultilinear X x x' Q om W = (Matrix.of fun i j : X.ι => X.du x x' 1 (W (.inl i)) j.1 j.2.1 j.2.2).det •
      (Q *ᵥ om fun i => W (.inr i)) := rfl

def FibreIntegrandAlternation (x x' : X.H) (Q : Matrix X.δ X.δ ℂ) (om : (X.H × X.H) [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) :
    (X.H × X.H) [⋀^(X.ι ⊕ Fin m)]→ₗ[ℝ] (X.δ → ℂ) :=
  MultilinearMap.alternatization (FibreIntegrandMultilinear X x x' Q om)

def c0 (s : ℂ) (m : ℕ) (x x' : X.H) : ℂ :=
  ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * (((Fintype.card X.ι).factorial * m.factorial : ℕ) : ℂ)⁻¹ *
    cexp (-∑ σ, (X.u x x' 1 σ).trace)

def FibreArgumentVectors (v : Fin m → X.H) : X.ι ⊕ Fin m → X.H × X.H := Sum.elim (fun i => ((0 : X.H), X.e i)) fun i => (v i, 0)

theorem kernelIntegrand_eq_smul_alternation (s : ℂ) (Ω : TwoVariableForm X m) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin m → X.H) (x' : X.H) :
    kernelIntegrand X s (raw X Ω) x a v x' = c0 X s m x x' • FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x')) (FibreArgumentVectors X v) := by
  simp only [kernelIntegrand, c0, FibreIntegrandAlternation, MultilinearMap.alternatization_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [MultilinearMap.domDomCongr_apply, fibreIntegrandMultilinear_apply, raw, FibreArgumentVectors]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  congr 1
  rw [mul_smul]
end ArtinGaloisProofs.FiberIntegralSmoothness
