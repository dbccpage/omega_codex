import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.KernelBounds
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

def IntegrandWeight (s : ℂ) (c : ℝ) (P M : ℕ) (x' : X.H) : ℝ := DetExpTraceWeight X s c x' * (X.sz x' ^ P * X.sz x' ^ M)

section
variable {s : ℂ} {P M : ℕ} {x₀ : X.H} {c : ℝ} (hx₀ : x₀ ∈ X.cone) (hK : KernelBoundsAtPoint X s P x₀ c)
  {Ω : TwoVariableForm X m} {a : FiniteAdelicGeneralLinear₂ K N} (hΩ : ContDiffOn ℝ ∞ (Ω a) (C2 X))
  (hG : ∀ k : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ᶠ x in nhds x₀, ∀ x' ∈ X.cone,
    ‖iteratedFDeriv ℝ k (fun y => Ω a (y, x')) x‖ ≤ C * X.sz x' ^ M * (1 + ‖x'‖) ^ L)
include hx₀ hK hΩ hG

theorem derivBounded_form_apply (W : Fin m → X.H × X.H) (b : X.δ) :
    Bd X.cone x₀ X.cone (fun x' => X.sz x' ^ M) (rho X) (fun x' x => Ω a (x, x') W b) := by
  have h0 : Bd X.cone x₀ X.cone (fun x' => X.sz x' ^ M) (rho X) (fun x' x => Ω a (x, x')) :=
    ⟨fun x' hx' => contDiffOn_section_fst X hΩ hx', fun k => by
      obtain ⟨C, L, h⟩ := hG k
      exact ⟨C, L, h⟩⟩
  exact h0.clm (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx₀
    ((ContinuousLinearMap.proj b).comp (ContinuousAlternatingMap.apply ℝ (X.H × X.H) (X.δ → ℂ) W))

theorem bd_comp (w : Fin m → X.H) (d : X.δ) :
    Bd X.cone x₀ X.cone (IntegrandWeight X s c P M) (rho X) (fun x' x => kernelIntegrand X s (raw X Ω) x a w x' d) := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have hρ := fun y (_ : y ∈ X.cone) => rho_ge X y
  have h1 : ∀ y ∈ X.cone, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have hQΩ : ∀ y ∈ X.cone, 0 ≤ X.sz y ^ P * X.sz y ^ M := fun y _ => by
    have := sz_pos X y; positivity
  have A := Bd.mul hU hx₀ (fun y hy => Wk_nonneg X s c hy) h1 hρ (derivBounded_kc X hx₀ hK)
    (Bd.const (fun _ => cst X m) ‖cst X m‖ (fun _ _ => by simp) h1)
  have T : ∀ τ : Equiv.Perm (X.ι ⊕ Fin m), Bd X.cone x₀ X.cone (fun y => X.sz y ^ P * X.sz y ^ M) (rho X)
      (fun x' x => ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (Matrix.of fun i j : X.ι => X.du x x' 1 (FibreArgumentVectors X w (τ (.inl i))) j.1 j.2.1 j.2.2).det *
        ∑ b, X.Q x x' 1 d b * Ω a (x, x') (fun i => FibreArgumentVectors X w (τ (.inr i))) b) := by
    intro τ
    have D := (Bd.mul hU hx₀ h1 h1 hρ
      (Bd.const (fun _ => ((Equiv.Perm.sign τ : ℤ) : ℂ)) 1
        (fun _ _ => by rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]) h1)
      (bd_det X hx₀ hK fun i => FibreArgumentVectors X w (τ (.inl i)))).of_eq (W' := fun _ => 1) fun _ _ => mul_one 1
    have S := Bd.sum Finset.univ hU hx₀ hQΩ hρ fun b _ =>
      Bd.mul hU hx₀ (fun y _ => by have := sz_pos X y; positivity) (fun y _ => by have := sz_pos X y; positivity) hρ
        (bd_Q X hx₀ hK d b) (derivBounded_form_apply X hx₀ hK hΩ hG (fun i => FibreArgumentVectors X w (τ (.inr i))) b)
    exact (Bd.mul hU hx₀ h1 hQΩ hρ D S).of_eq fun _ _ => one_mul _
  have Sm := Bd.sum Finset.univ hU hx₀ hQΩ hρ fun τ _ => T τ
  refine ((Bd.mul hU hx₀ (fun y hy => mul_nonneg (Wk_nonneg X s c hy) zero_le_one) hQΩ hρ A Sm).of_eq
    fun y _ => by simp only [IntegrandWeight, mul_one]).congr fun x' x => ?_
  rw [kernelIntegrand_component]

theorem bd_co : Bd X.cone x₀ X.cone (IntegrandWeight X s c P M) (rho X) (fun x' x => co X s Ω a x' x) := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have hρ := fun y (_ : y ∈ X.cone) => rho_ge X y
  have hW : ∀ y ∈ X.cone, 0 ≤ IntegrandWeight X s c P M y := fun y hy => by
    have := sz_pos X y; have := Wk_nonneg X s c hy; unfold IntegrandWeight; positivity
  have inner : ∀ t : Fin m → X.ι, Bd X.cone x₀ X.cone (IntegrandWeight X s c P M) (rho X)
      (fun x' x => ∑ d, ContinuousLinearMap.single ℝ (fun _ : X.δ => ℂ) d
        (kernelIntegrand X s (raw X Ω) x a (fun i => X.e (t i)) x' d)) := fun t =>
    Bd.sum Finset.univ hU hx₀ hW hρ fun d _ =>
      (bd_comp X hx₀ hK hΩ hG (fun i => X.e (t i)) d).clm hU hx₀ (ContinuousLinearMap.single ℝ (fun _ : X.δ => ℂ) d)
  refine (Bd.sum Finset.univ hU hx₀ hW hρ fun t _ => (inner t).clm hU hx₀
    (ContinuousLinearMap.single ℝ (fun _ : Fin m → X.ι => X.δ → ℂ) t)).congr fun x' x => ?_
  funext t0 d0
  simp [co, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_eq_single t0 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [Finset.sum_apply, Pi.single_apply]

theorem derivBounded_bundledFibreKernel (Lv : ((Fin m → X.ι) → X.δ → ℂ) →L[ℝ] (X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ)))
    (hLv : ∀ f, Lv (EvalOnBasisTuples X m f) = f) :
    Bd X.cone x₀ X.cone (IntegrandWeight X s c P M) (rho X) (fun x' x => BundledFibreKernel X s Ω a x x') :=
  ((bd_co X hx₀ hK hΩ hG).clm (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx₀ Lv).congr fun x' x => (BA_eq_of_left_inverse X s Ω a Lv hLv x x').symm
end
end ArtinGaloisProofs.FiberIntegralSmoothness
