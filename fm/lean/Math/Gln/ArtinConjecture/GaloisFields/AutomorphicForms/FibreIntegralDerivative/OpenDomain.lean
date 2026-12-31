import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.HolomorphicTopFormClosed
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z

theorem contDiffAt_finset_prod_complex {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : Type} (t : Finset α)
    (f : α → E → ℂ) (x : E) (h : ∀ i ∈ t, ContDiffAt ℂ ⊤ (f i) x) :
    ContDiffAt ℂ ⊤ (fun y => ∏ i ∈ t, f i y) x := by
  induction t using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def mat (ζ : X.ι → ℂ) (σ : X.Φ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b => ζ (σ, a, b)

theorem contDiff_mat_entry (σ : X.Φ) (a b : Fin N) : ContDiff ℂ ⊤ (fun ζ : X.ι → ℂ => mat X ζ σ a b) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X.ι => ℂ) (σ, a, b)).contDiff

theorem contDiff_mvPolynomial_eval_mat (σ : X.Φ) (P : MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiff ℂ ⊤ (fun ζ : X.ι → ℂ => MvPolynomial.eval (fun x => mat X ζ σ x.1 x.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_mat_entry X σ i.1 i.2)

theorem contDiff_det_mat (σ : X.Φ) : ContDiff ℂ ⊤ (fun ζ : X.ι → ℂ => (mat X ζ σ).det) := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun π _ => ContDiff.const_smul _ ?_
  exact contDiff_prod fun i _ => contDiff_mat_entry X σ _ _

theorem contDiff_sum_trace_mat : ContDiff ℂ ⊤ (fun ζ : X.ι → ℂ => ∑ σ, (mat X ζ σ).trace) := by
  refine ContDiff.sum fun σ _ => ?_
  simp only [Matrix.trace, Matrix.diag]
  exact ContDiff.sum fun i _ => contDiff_mat_entry X σ i i

def pd (ζ : X.ι → ℂ) : ℂ := ∏ σ, (mat X ζ σ).det

def yv (ζ : X.ι → ℂ) (σ : K →+* ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  if h : σ ∈ X.Φ then (mat X ζ ⟨σ, h⟩)⁻¹ else (1 : GL (Fin N) K).val.map σ

def DetNormalisedTensor (ζ : X.ι → ℂ) : Matrix X.δ X.δ ℂ :=
  (∏ σ : X.Φ, (mat X ζ σ).det ^ (-(N : ℤ))) • X.tensorRepMatrix (yv X ζ)

def Psi (s : ℂ) (b c : X.δ) (ζ : X.ι → ℂ) : ℂ :=
  pd X ζ ^ s * cexp (-∑ σ, (mat X ζ σ).trace) * DetNormalisedTensor X ζ b c

def Og : Set (X.ι → ℂ) := {ζ | (∀ σ, (mat X ζ σ).det ≠ 0) ∧ pd X ζ ∈ slitPlane}

theorem contDiffAt_representation_entry (σ : K →+* ℂ) (i j : Fin (X.d σ)) {ζ₀ : X.ι → ℂ} (h0 : ζ₀ ∈ Og X) :
    ContDiffAt ℂ ⊤ (fun ζ => if h : (yv X ζ σ).det ≠ 0 then
      X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) i j else 0) ζ₀ := by
  by_cases hσ : σ ∈ X.Φ
  · set σ' : X.Φ := ⟨σ, hσ⟩
    obtain ⟨ξ', hξ', ⟨m, P, hP⟩, -⟩ := X.hw σ
    have hopen : {ζ : X.ι → ℂ | (mat X ζ σ').det ≠ 0} ∈ nhds ζ₀ :=
      ((contDiff_det_mat X σ').continuous.isOpen_preimage _ isOpen_ne).mem_nhds (h0.1 σ')
    have heq : (fun ζ => MvPolynomial.eval (fun x => mat X ζ σ' x.1 x.2) (P j i) / (mat X ζ σ').det ^ m)
        =ᶠ[nhds ζ₀] (fun ζ => if h : (yv X ζ σ).det ≠ 0 then
          X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) i j else 0) := by
      filter_upwards [hopen] with ζ hζ
      have hd : ((mat X ζ σ')⁻¹).det ≠ 0 := by
        simpa [Matrix.det_nonsing_inv] using hζ
      have hy : yv X ζ σ = (mat X ζ σ')⁻¹ := by simp [yv, hσ, σ']
      set g := GeneralLinearGroup.mkOfDetNeZero _ hζ
      have hg : GeneralLinearGroup.mkOfDetNeZero _ (hy ▸ hd) = g⁻¹ := by
        ext a b
        simp [g, GeneralLinearGroup.mkOfDetNeZero, hy, Matrix.coe_units_inv]
      rw [dif_pos (hy ▸ hd)]
      rw [hg]
      have h1 := congrFun (congrFun (hξ' g) j) i
      simp only [Matrix.transpose_apply] at h1
      have h2 := hP g j i
      have hgv : g.val = mat X ζ σ' := rfl
      rw [hgv] at h2
      rw [← h2, h1]
      field_simp [pow_ne_zero m hζ]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
    exact ((contDiff_mvPolynomial_eval_mat X σ' (P j i)).contDiffAt).div ((contDiff_det_mat X σ').contDiffAt.pow m)
      (pow_ne_zero m (h0.1 σ'))
  · have : (fun ζ => if h : (yv X ζ σ).det ≠ 0 then
        X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) i j else 0) =
        fun _ => if h : ((1 : GL (Fin N) K).val.map σ).det ≠ 0 then
          X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) i j else 0 := by
      funext ζ; simp [yv, hσ]
    rw [this]; exact contDiffAt_const

theorem contDiffAt_Qt_entry (b c : X.δ) {ζ₀ : X.ι → ℂ} (h0 : ζ₀ ∈ Og X) : ContDiffAt ℂ ⊤ (fun ζ => DetNormalisedTensor X ζ b c) ζ₀ := by
  simp only [DetNormalisedTensor, Matrix.smul_apply, smul_eq_mul, Setup.tensorRepMatrix, Matrix.of_apply]
  refine (contDiffAt_finset_prod_complex _ _ _ fun σ _ => ?_).mul (contDiffAt_finset_prod_complex _ _ _ fun σ _ => contDiffAt_representation_entry X σ _ _ h0)
  have he : (fun ζ : X.ι → ℂ => (mat X ζ σ).det ^ (-(N : ℤ))) = fun ζ => ((mat X ζ σ).det ^ N)⁻¹ := by
    funext ζ; simp [_root_.zpow_neg]
  rw [he]
  exact ((contDiff_det_mat X σ).contDiffAt.pow N).inv (pow_ne_zero N (h0.1 σ))

theorem contDiffAt_Psi (s : ℂ) (b c : X.δ) {ζ₀ : X.ι → ℂ} (h0 : ζ₀ ∈ Og X) : ContDiffAt ℂ ⊤ (Psi X s b c) ζ₀ := by
  have hpd : ContDiff ℂ ⊤ (pd X) := contDiff_prod fun σ _ => contDiff_det_mat X σ
  have hne : pd X ζ₀ ≠ 0 := slitPlane_ne_zero h0.2
  have hcp : ContDiffAt ℂ ⊤ (fun ζ => pd X ζ ^ s) ζ₀ := by
    have hev : (fun ζ => cexp (Complex.log (pd X ζ) * s)) =ᶠ[nhds ζ₀] (fun ζ => pd X ζ ^ s) := by
      filter_upwards [(hpd.continuous.isOpen_preimage _ isOpen_ne).mem_nhds hne] with ζ hζ
      rw [Complex.cpow_def_of_ne_zero hζ]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    exact (((Complex.contDiffAt_log h0.2).comp ζ₀ hpd.contDiffAt).mul contDiffAt_const).cexp
  exact (hcp.mul ((contDiff_sum_trace_mat X).contDiffAt.neg.cexp)).mul (contDiffAt_Qt_entry X b c h0)

theorem isOpen_Og : IsOpen (Og X) := by
  have hpd : Continuous (pd X) := (contDiff_prod fun σ _ => contDiff_det_mat X σ).continuous
  refine IsOpen.inter ?_ (Complex.isOpen_slitPlane.preimage hpd)
  have he : {ζ : X.ι → ℂ | ∀ σ, (mat X ζ σ).det ≠ 0} = ⋂ σ, {ζ | (mat X ζ σ).det ≠ 0} := by
    ext; simp
  change IsOpen {ζ : X.ι → ℂ | ∀ σ, (mat X ζ σ).det ≠ 0}
  rw [he]
  exact isOpen_iInter_of_finite fun σ => (contDiff_det_mat X σ).continuous.isOpen_preimage _ isOpen_ne

end ArtinGaloisProofs.FiberIntegralDerivative
