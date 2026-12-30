import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.PolynomialLeftBounds
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

section gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Pm : Type} {U B : Set E} {S : Set Pm}

theorem cl_re (hU : IsOpen U) (hBU : B ⊆ U) {wt : Pm → ℝ} {h : E → Pm → ℂ} (hh : IsWeightedSmooth U B S wt h) :
    IsWeightedSmooth U B S wt (fun y p => (((h y p).re : ℝ) : ℂ)) := by
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM with hL
  have hL1 : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    simp only [hL, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      one_mul, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z
  have e : ∀ p, (fun y => (((h y p).re : ℝ) : ℂ)) = L ∘ (fun y => h y p) := fun p => rfl
  refine ⟨fun p hp => ?_, fun k => ?_⟩
  · rw [e p]; exact L.contDiff.comp_contDiffOn (hh.1 p hp)
  obtain ⟨C, hC, hb⟩ := hh.2 k
  refine ⟨C, hC, fun y hy p hp => ?_⟩
  rw [e p]
  have hcd := ((hh.1 p hp).contDiffAt (hU.mem_nhds (hBU hy))).of_le (le_inf k)
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fun y => h y p) y‖ := L.norm_iteratedFDeriv_comp_left hcd le_rfl
    _ ≤ 1 * (C * wt p) := mul_le_mul hL1 (hb y hy p hp) (norm_nonneg _) zero_le_one
    _ = C * wt p := one_mul _

theorem tr_fd {wt : Pm → ℝ} (hw : ∀ p ∈ S, 0 ≤ wt p) {h : E → Pm → ℂ} (hh : IsWeightedSmooth U {0} S wt h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ (f : E → ℂ) (x' : E), (∀ z, f (z + x') = h z p) →
      ‖f x'‖ ≤ C * wt p ∧ ‖fderiv ℝ f x'‖ ≤ C * wt p := by
  obtain ⟨C, hC, hb⟩ := cl_fderiv hw hh
  refine ⟨C, hC, fun p hp f x' hf => ?_⟩
  have e1 : (fun z => f (z + x')) = fun z => h z p := funext hf
  have e2 : fderiv ℝ f x' = fderiv ℝ (fun z => h z p) 0 := by
    rw [← e1, fderiv_comp_add_right, zero_add]
  have := hb 0 (mem_singleton 0) p hp
  refine ⟨?_, ?_⟩
  · have h0 := hf 0; rw [zero_add] at h0; rw [h0]; exact this.1
  · rw [e2]; exact this.2
end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hm_add_apply (z x : X.H) (σ : X.Φ) : hm ((z + x) σ) = hm (z σ) + hm (x σ) := by
  rw [Pi.add_apply]; exact ArtinGaloisProofs.z6quo.hermitianMatrix_add₆ _ _

theorem translation_parameter_bounds {B₀ : Set X.H} (hB : IsCompact B₀) (hBc : B₀ ⊆ X.cone) :
    (∀ (σ : X.Φ) (a b : Fin N), IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ) (fun p : X.H × X.H => 1 + ‖p.2‖)
      (fun z p => hm ((z + p.2) σ) a b)) ∧
    (∀ (σ : X.Φ) (a b : Fin N), IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ) (fun p : X.H × X.H => 1 + ‖p.2‖)
      (fun z p => (hm ((z + p.2) σ) * (hm (p.1 σ))⁻¹) a b)) ∧
    (∀ (n : ℕ) (σ : X.Φ), ∃ A : ℝ, ∀ p ∈ B₀ ×ˢ (univ : Set X.H), ‖(hm (p.1 σ)).det ^ n‖ ≤ A) := by
  have hU : IsOpen (univ : Set X.H) := isOpen_univ
  have hBU : ({0} : Set X.H) ⊆ univ := subset_univ _
  have h0 : ∀ p ∈ B₀ ×ˢ (univ : Set X.H), (0 : ℝ) ≤ 1 + ‖p.2‖ := fun p _ => zero_le_one.trans (wt_one X p.2)
  have h1 : ∀ p ∈ B₀ ×ˢ (univ : Set X.H), (1 : ℝ) ≤ 1 + ‖p.2‖ := fun p _ => wt_one X p.2
  have hent : ∀ (σ : X.Φ) (a b : Fin N), IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ) (fun p : X.H × X.H => 1 + ‖p.2‖)
      (fun z p => hm ((z + p.2) σ) a b) := by
    intro σ a b
    have t1 : IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ) (fun p : X.H × X.H => 1 + ‖p.2‖) (fun z _ => hm (z σ) a b) :=
      cl_mono (cl_smooth (S := B₀ ×ˢ (univ : Set X.H)) hU isCompact_singleton hBU (contDiff_hm_apply X σ a b).contDiffOn)
        (fun p hp => h1 p hp)
    have t2 : IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ) (fun p : X.H × X.H => 1 + ‖p.2‖) (fun _ p => hm (p.2 σ) a b) :=
      cl_par h0 (fun p => hm (p.2 σ) a b) 2 (fun p _ => norm_hm_apply_le X p.2 σ a b)
    have := cl_add hU hBU t1 t2
    simpa only [hm_add_apply, Matrix.add_apply] using this
  have hinv : ∀ (σ : X.Φ) (a b : Fin N), ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ B₀, ‖(hm (x σ))⁻¹ a b‖ ≤ A := by
    intro σ a b
    obtain ⟨A, hA⟩ := hB.exists_bound_of_continuousOn ((contDiffOn_hm_inv_apply X σ a b).continuousOn.mono hBc)
    exact ⟨max A 0, le_max_right _ _, fun x hx => (hA x hx).trans (le_max_left _ _)⟩
  refine ⟨hent, fun σ a b => ?_, fun n σ => ?_⟩
  · have hI : ∀ i j : Fin N, IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ) (fun _ : X.H × X.H => (1 : ℝ))
        (fun _ p => (hm (p.1 σ))⁻¹ i j) := by
      intro i j
      obtain ⟨A, hA0, hA⟩ := hinv σ i j
      refine cl_par (U := univ) (B := {0}) (S := B₀ ×ˢ (univ : Set X.H)) (wt := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun p => (hm (p.1 σ))⁻¹ i j) A ?_
      intro p hp
      have hp1 : p.1 ∈ B₀ := (Set.mem_prod.1 hp).1
      calc ‖(hm (p.1 σ))⁻¹ i j‖ ≤ A := hA p.1 hp1
        _ = A * 1 := (mul_one A).symm
    have := isWeightedSmooth_matrix_mul_apply hU hBU h0 (fun _ _ => zero_le_one) (hent σ) hI a b
    exact cl_mono this (fun p _ => by rw [mul_one])
  · obtain ⟨A, hA⟩ := hB.exists_bound_of_continuousOn (((contDiff_det_hm X σ).pow n).continuous.continuousOn (s := B₀))
    exact ⟨A, fun p hp => hA p.1 hp.1⟩

end ArtinGaloisProofs.z6ker
