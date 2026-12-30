import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.DerivativeBoundedFamilies
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy

section mat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {n : Type} [Fintype n] [DecidableEq n]

def MatrixContDiffOn (A : E → Matrix n n ℂ) (s : Set E) : Prop := ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) s

theorem matrixContDiffOn_mul {A B : E → Matrix n n ℂ} (hA : MatrixContDiffOn A s) (hB : MatrixContDiffOn B s) : MatrixContDiffOn (fun p => A p * B p) s := fun i j => by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

theorem matrixContDiffOn_sub {A B : E → Matrix n n ℂ} (hA : MatrixContDiffOn A s) (hB : MatrixContDiffOn B s) : MatrixContDiffOn (fun p => A p - B p) s := fun i j => by
  simp only [Matrix.sub_apply]
  exact (hA i j).sub (hB i j)

theorem matrixContDiffOn_const (A : Matrix n n ℂ) : MatrixContDiffOn (fun _ : E => A) s := fun _ _ => contDiffOn_const

theorem contDiffOn_det₂ {A : E → Matrix n n ℂ} (hA : MatrixContDiffOn A s) : ContDiffOn ℝ ∞ (fun p => (A p).det) s := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hA (σ i) i)

theorem matrixContDiffOn_inv {A : E → Matrix n n ℂ} (hA : MatrixContDiffOn A s) (hd : ∀ p ∈ s, (A p).det ≠ 0) : MatrixContDiffOn (fun p => (A p)⁻¹) s := by
  intro i j
  have e : ∀ p, (A p)⁻¹ i j = ((A p).det)⁻¹ * ((A p).updateRow j (Pi.single i 1)).det := fun p => by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [e]
  refine ((contDiffOn_det₂ hA).inv hd).mul (contDiffOn_det₂ fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hA a b

theorem contDiffOn_mvPolynomial_eval {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → E → ℂ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun p => MvPolynomial.eval (fun i => f i p) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiffOn_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf i)
end mat

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

def hmE (a b : Fin N) : (Fin N → Fin N → ℝ) →ₗ[ℝ] ℂ where
  toFun x := hm x a b
  map_add' x y := by rw [ArtinGaloisProofs.z6quo.hermitianMatrix_add₆, Matrix.add_apply]
  map_smul' c x := by rw [ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul]

theorem matrixContDiffOn_hermitianMatrix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (L : E →L[ℝ] X.H) (σ : X.Φ) :
    MatrixContDiffOn (fun p => hm (L p σ)) s := fun a b => by
  have h1 : ContDiff ℝ ∞ (fun y : Fin N → Fin N → ℝ => hm y a b) :=
    (LinearMap.toContinuousLinearMap (hmE (N := N) a b)).contDiff
  have h2 : ContDiff ℝ ∞ (fun p : E => L p σ) := ((ContinuousLinearMap.proj σ).comp L).contDiff
  exact (h1.comp h2).contDiffOn

abbrev C2 : Set (X.H × X.H) := X.cone ×ˢ X.cone

theorem matrixContDiffOn_hermitianMatrix_fst (σ : X.Φ) : MatrixContDiffOn (fun p : X.H × X.H => hm (p.1 σ)) (C2 X) :=
  matrixContDiffOn_hermitianMatrix X (ContinuousLinearMap.fst ℝ X.H X.H) σ
theorem matrixContDiffOn_hermitianMatrix_snd (σ : X.Φ) : MatrixContDiffOn (fun p : X.H × X.H => hm (p.2 σ)) (C2 X) :=
  matrixContDiffOn_hermitianMatrix X (ContinuousLinearMap.snd ℝ X.H X.H) σ

theorem matrixContDiffOn_hm_inv (σ : X.Φ) : MatrixContDiffOn (fun p : X.H × X.H => (hm (p.1 σ))⁻¹) (C2 X) :=
  matrixContDiffOn_inv (matrixContDiffOn_hermitianMatrix_fst X σ) fun p hp => det_hm_ne_zero X hp.1 σ

theorem matrixContDiffOn_u (σ : X.Φ) : MatrixContDiffOn (fun p : X.H × X.H => X.u p.1 p.2 1 σ) (C2 X) := by
  simp only [Setup.u]
  exact matrixContDiffOn_mul (matrixContDiffOn_mul (matrixContDiffOn_hermitianMatrix_snd X σ) (matrixContDiffOn_const _)) (matrixContDiffOn_hm_inv X σ)

theorem matrixContDiffOn_du (w : X.H × X.H) (σ : X.Φ) : MatrixContDiffOn (fun p : X.H × X.H => X.du p.1 p.2 1 w σ) (C2 X) := by
  simp only [Setup.du]
  exact matrixContDiffOn_sub (matrixContDiffOn_mul (matrixContDiffOn_mul (matrixContDiffOn_const _) (matrixContDiffOn_const _)) (matrixContDiffOn_hm_inv X σ))
    (matrixContDiffOn_mul (matrixContDiffOn_mul (matrixContDiffOn_u X σ) (matrixContDiffOn_const _)) (matrixContDiffOn_hm_inv X σ))

theorem contDiffOn_det_u (σ : X.Φ) : ContDiffOn ℝ ∞ (fun p : X.H × X.H => (X.u p.1 p.2 1 σ).det) (C2 X) := contDiffOn_det₂ (matrixContDiffOn_u X σ)

theorem contDiffOn_dete_univ : ContDiffOn ℝ ∞ (fun y : X.H => X.detProduct₂ y) Set.univ := by
  simp only [Setup.detProduct₂]
  refine contDiffOn_prod fun σ _ => ?_
  exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_det₂ (matrixContDiffOn_hermitianMatrix X (ContinuousLinearMap.id ℝ X.H) σ))

theorem contDiffOn_kc (s : ℂ) : ContDiffOn ℝ ∞ (fun p : X.H × X.H => kc X s p.1 p.2) (C2 X) := by
  have hq : ContDiffOn ℝ ∞ (fun p : X.H × X.H => X.detProduct₂ p.2 / X.detProduct₂ p.1) (C2 X) :=
    ((contDiffOn_dete_univ X).comp contDiff_snd.contDiffOn (fun _ _ => Set.mem_univ _)).div
      ((contDiffOn_dete_univ X).comp contDiff_fst.contDiffOn (fun _ _ => Set.mem_univ _))
      (fun p hp => (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hp.1).ne')
  have hpos : ∀ p ∈ C2 X, 0 < X.detProduct₂ p.2 / X.detProduct₂ p.1 := fun p hp =>
    div_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hp.2) (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hp.1)
  have e : ∀ p ∈ C2 X, kc X s p.1 p.2 =
      cexp ((Real.log (X.detProduct₂ p.2 / X.detProduct₂ p.1) : ℂ) * s) * cexp (-∑ σ, (X.u p.1 p.2 1 σ).trace) := by
    intro p hp
    simp only [kc]
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hpos p hp).ne'), Complex.ofReal_log (hpos p hp).le]
  refine ContDiffOn.congr ?_ e
  refine ContDiffOn.mul (ContDiffOn.cexp ?_) (ContDiffOn.cexp ?_)
  · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hq.log fun p hp => (hpos p hp).ne')).mul contDiffOn_const
  · refine ContDiffOn.neg (ContDiffOn.sum fun σ _ => ?_)
    simp only [Matrix.trace, Matrix.diag]
    exact ContDiffOn.sum fun i _ => matrixContDiffOn_u X σ i i
end ArtinGaloisProofs.FiberIntegralSmoothness
