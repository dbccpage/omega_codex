import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.WeightedSmoothClass
set_option autoImplicit false
open Set Filter Topology Complex
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.z6ker

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Pm : Type}
variable {U B : Set E} {S : Set Pm}

theorem cl_neg {wt : Pm → ℝ} {h : E → Pm → ℂ} (hh : IsWeightedSmooth U B S wt h) : IsWeightedSmooth U B S wt (fun y p => -h y p) := by
  refine ⟨fun p hp => (hh.1 p hp).neg, fun k => ?_⟩
  obtain ⟨C, hC, hb⟩ := hh.2 k
  refine ⟨C, hC, fun y hy p hp => ?_⟩
  have e : (fun y => -h y p) = -(fun y => h y p) := rfl
  rw [e, iteratedFDeriv_neg_apply, norm_neg]
  exact hb y hy p hp

theorem cl_sub (hU : IsOpen U) (hBU : B ⊆ U) {wt : Pm → ℝ} {h g : E → Pm → ℂ}
    (hh : IsWeightedSmooth U B S wt h) (hg : IsWeightedSmooth U B S wt g) : IsWeightedSmooth U B S wt (fun y p => h y p - g y p) := by
  simpa [sub_eq_add_neg] using cl_add hU hBU hh (cl_neg hg)

theorem cl_one {wt : Pm → ℝ} (hw : ∀ p ∈ S, 1 ≤ wt p) (D : ℕ) : IsWeightedSmooth U B S (fun p => wt p ^ D) (fun _ _ => 1) :=
  cl_par (fun p hp => pow_nonneg (zero_le_one.trans (hw p hp)) D) (fun _ => 1) 1
    (fun p hp => by simpa using one_le_pow₀ (hw p hp))

theorem cl_prod (hU : IsOpen U) (hBU : B ⊆ U) {wt : Pm → ℝ} (hw : ∀ p ∈ S, 1 ≤ wt p) {ι : Type}
    (s : Finset ι) (D : ι → ℕ) {h : ι → E → Pm → ℂ} (hh : ∀ i ∈ s, IsWeightedSmooth U B S (fun p => wt p ^ D i) (h i)) :
    IsWeightedSmooth U B S (fun p => wt p ^ (∑ i ∈ s, D i)) (fun y p => ∏ i ∈ s, h i y p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cl_one (U := U) (B := B) hw 0
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have := cl_mul hU hBU (fun p hp => pow_nonneg (zero_le_one.trans (hw p hp)) (D a))
      (hh a (Finset.mem_insert_self a s)) (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))
    exact cl_mono this (fun p _ => by rw [pow_add])

theorem cl_eval' {σ : Type} (P : MvPolynomial σ ℂ) : ∃ D : ℕ, ∀ (U B : Set E) (S : Set Pm) (wt : Pm → ℝ)
    (v : σ → E → Pm → ℂ), IsOpen U → B ⊆ U → (∀ p ∈ S, 1 ≤ wt p) → (∀ i, IsWeightedSmooth U B S wt (v i)) →
    IsWeightedSmooth U B S (fun p => wt p ^ D) (fun y p => MvPolynomial.eval (fun i => v i y p) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun U B S wt v _ _ hw _ => ?_⟩
    simp only [MvPolynomial.eval_C]
    exact cl_par (fun p hp => by positivity) (fun _ => a) ‖a‖ (fun p _ => by simp)
  | add P Q hP hQ =>
    obtain ⟨D1, h1⟩ := hP
    obtain ⟨D2, h2⟩ := hQ
    refine ⟨max D1 D2, fun U B S wt v hU hBU hw hv => ?_⟩
    simp only [map_add]
    exact cl_add hU hBU (cl_mono (h1 U B S wt v hU hBU hw hv)
      (fun p hp => pow_le_pow_right₀ (hw p hp) (le_max_left _ _)))
      (cl_mono (h2 U B S wt v hU hBU hw hv) (fun p hp => pow_le_pow_right₀ (hw p hp) (le_max_right _ _)))
  | mul_X P i hP =>
    obtain ⟨D, h1⟩ := hP
    refine ⟨D + 1, fun U B S wt v hU hBU hw hv => ?_⟩
    simp only [map_mul, MvPolynomial.eval_X]
    have := cl_mul hU hBU (fun p hp => pow_nonneg (zero_le_one.trans (hw p hp)) D)
      (h1 U B S wt v hU hBU hw hv) (hv i)
    exact cl_mono this (fun p _ => by rw [pow_succ])

theorem Cl_const_mul₂ {wt : Pm → ℝ} (hU : IsOpen U) (hBU : B ⊆ U) (hw : ∀ p ∈ S, 0 ≤ wt p) (c : ℂ)
    {h : E → Pm → ℂ} (hh : IsWeightedSmooth U B S wt h) : IsWeightedSmooth U B S wt (fun y p => c * h y p) := by
  have h1 : IsWeightedSmooth U B S (fun _ => (1 : ℝ)) (fun _ _ => c) := cl_par (fun _ _ => zero_le_one) (fun _ => c) ‖c‖ (fun p _ => by simp)
  have := cl_mul hU hBU (fun _ _ => zero_le_one) h1 hh
  exact cl_mono this (fun p _ => by rw [one_mul])

theorem cl_fderiv {wt : Pm → ℝ} (hw : ∀ p ∈ S, 0 ≤ wt p) {h : E → Pm → ℂ} (hh : IsWeightedSmooth U B S wt h) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ∈ B, ∀ p ∈ S, ‖h y p‖ ≤ C * wt p ∧ ‖fderiv ℝ (fun y => h y p) y‖ ≤ C * wt p := by
  obtain ⟨C0, h0, b0⟩ := hh.2 0
  obtain ⟨C1, h1, b1⟩ := hh.2 1
  refine ⟨C0 + C1, add_nonneg h0 h1, fun y hy p hp => ⟨?_, ?_⟩⟩
  · have := b0 y hy p hp
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h1) (hw p hp))
  · have := b1 y hy p hp
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h0) (hw p hp))

end ArtinGaloisProofs.z6ker
