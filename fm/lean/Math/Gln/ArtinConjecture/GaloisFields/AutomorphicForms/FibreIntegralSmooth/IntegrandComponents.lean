import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.SmoothEntries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

theorem xi_eq (σ : K →+* ℂ) : ∃ (k : ℕ) (P : Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ),
    ∀ (g : GL (Fin N) ℂ) a b,
      X.ξ σ g a b = MvPolynomial.eval (fun x => (g⁻¹).val x.1 x.2) (P b a) / (g⁻¹).val.det ^ k := by
  obtain ⟨ξ', hξ', hHW⟩ := X.hw σ
  obtain ⟨k, P, hP⟩ := hHW.1
  refine ⟨k, P, fun g a b => ?_⟩
  have h1 : X.ξ σ g a b = ξ' g⁻¹ b a := by rw [hξ', inv_inv, Matrix.transpose_apply]
  rw [h1, eq_div_iff (pow_ne_zero _ (Matrix.GeneralLinearGroup.det_ne_zero _)), hP]

def InverseFactorAtEmbedding (p : X.H × X.H) (σ : K →+* ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  if h : σ ∈ X.Φ then (X.u p.1 p.2 1 ⟨σ, h⟩)⁻¹ else (1 : GL (Fin N) K).val.map σ

theorem Q_eq (p : X.H × X.H) : X.Q p.1 p.2 1 = (∏ σ : X.Φ, (X.u p.1 p.2 1 σ).det ^ (-(N : ℤ))) • X.tensorRepMatrix (InverseFactorAtEmbedding X p) := rfl

def tf (σ : K →+* ℂ) (b b' : X.δ) (p : X.H × X.H) : ℂ :=
  if h : (InverseFactorAtEmbedding X p σ).det ≠ 0 then X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) (b σ) (b' σ) else 0

theorem tensor_inverseFactor_eq_prod (p : X.H × X.H) (b b' : X.δ) : X.tensorRepMatrix (InverseFactorAtEmbedding X p) b b' = ∏ σ, tf X σ b b' p := rfl

theorem contDiffOn_tensorFactor (σ : K →+* ℂ) (b b' : X.δ) : ContDiffOn ℝ ∞ (tf X σ b b') (C2 X) := by
  by_cases hσ : σ ∈ X.Φ
  · obtain ⟨k, P, hP⟩ := xi_eq X σ
    have e : ∀ p ∈ C2 X, tf X σ b b' p = MvPolynomial.eval (fun x => X.u p.1 p.2 1 ⟨σ, hσ⟩ x.1 x.2) (P (b' σ) (b σ)) *
        ((X.u p.1 p.2 1 ⟨σ, hσ⟩).det ^ k)⁻¹ := by
      intro p hp
      have hu : IsUnit (X.u p.1 p.2 1 ⟨σ, hσ⟩).det := (u_det_ne X hp.1 hp.2 1 _).isUnit
      have hY : InverseFactorAtEmbedding X p σ = (X.u p.1 p.2 1 ⟨σ, hσ⟩)⁻¹ := by rw [InverseFactorAtEmbedding, dif_pos hσ]
      have hd : (InverseFactorAtEmbedding X p σ).det ≠ 0 := by
        rw [hY, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hu.ne_zero
      have hv : ((GeneralLinearGroup.mkOfDetNeZero (InverseFactorAtEmbedding X p σ) hd)⁻¹).val = X.u p.1 p.2 1 ⟨σ, hσ⟩ := by
        rw [Matrix.coe_units_inv]
        show (InverseFactorAtEmbedding X p σ)⁻¹ = _
        rw [hY, Matrix.nonsing_inv_nonsing_inv _ hu]
      unfold tf
      rw [dif_pos hd, hP, hv, div_eq_mul_inv]
    refine ContDiffOn.congr ?_ e
    have h1 : ContDiffOn ℝ ∞ (fun p : X.H × X.H =>
        MvPolynomial.eval (fun x => X.u p.1 p.2 1 ⟨σ, hσ⟩ x.1 x.2) (P (b' σ) (b σ))) (C2 X) :=
      contDiffOn_mvPolynomial_eval (P (b' σ) (b σ)) (fun (x : Fin N × Fin N) (p : X.H × X.H) => X.u p.1 p.2 1 ⟨σ, hσ⟩ x.1 x.2)
        fun x : Fin N × Fin N => matrixContDiffOn_u X ⟨σ, hσ⟩ x.1 x.2
    have h2 : ContDiffOn ℝ ∞ (fun p : X.H × X.H => (X.u p.1 p.2 1 ⟨σ, hσ⟩).det ^ k) (C2 X) :=
      (contDiffOn_det_u X ⟨σ, hσ⟩).pow k
    exact h1.mul (h2.inv fun p hp => pow_ne_zero _ (u_det_ne X hp.1 hp.2 1 _))
  · have e : ∀ p, tf X σ b b' p = tf X σ b b' (0, 0) := fun p => by
      unfold tf InverseFactorAtEmbedding
      simp only [dif_neg hσ]
    refine ContDiffOn.congr contDiffOn_const fun p _ => e p

theorem contDiffOn_Q_entry (b b' : X.δ) : ContDiffOn ℝ ∞ (fun p : X.H × X.H => X.Q p.1 p.2 1 b b') (C2 X) := by
  simp only [Q_eq, Matrix.smul_apply, smul_eq_mul, tensor_inverseFactor_eq_prod, _root_.zpow_neg, zpow_natCast]
  refine ContDiffOn.mul (contDiffOn_prod fun σ _ => ((contDiffOn_det_u X σ).pow N).inv ?_)
    (contDiffOn_prod fun σ _ => contDiffOn_tensorFactor X σ b b')
  exact fun p hp => pow_ne_zero _ (u_det_ne X hp.1 hp.2 1 σ)

theorem contDiffOn_form_apply {Ω : TwoVariableForm X m} (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (C2 X)) (W : Fin m → X.H × X.H) (b : X.δ) :
    ContDiffOn ℝ ∞ (fun p : X.H × X.H => Ω a p W b) (C2 X) := by
  let L : ((X.H × X.H) [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj b).comp (ContinuousAlternatingMap.apply ℝ (X.H × X.H) (X.δ → ℂ) W)
  exact L.contDiff.comp_contDiffOn hΩ

def cst (m : ℕ) : ℂ := (((Fintype.card X.ι).factorial * m.factorial : ℕ) : ℂ)⁻¹

theorem kernelIntegrand_component (s : ℂ) (Ω : TwoVariableForm X m) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (w : Fin m → X.H) (x' : X.H) (d : X.δ) :
    kernelIntegrand X s (raw X Ω) x a w x' d = kc X s x x' * cst X m * ∑ τ : Equiv.Perm (X.ι ⊕ Fin m),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' 1 (FibreArgumentVectors X w (τ (.inl i))) j.1 j.2.1 j.2.2).det *
        ∑ b, X.Q x x' 1 d b * Ω a (x, x') (fun i => FibreArgumentVectors X w (τ (.inr i))) b := by
  unfold kernelIntegrand
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, raw, FibreArgumentVectors, kc, cst]
  ring
end ArtinGaloisProofs.FiberIntegralSmoothness
