import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.TranslationParameters
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def EvP (P : MvPolynomial (Fin N × Fin N) ℂ) (D : ℕ) : Prop :=
  ∀ (U B : Set X.H) (S : Set (X.H × X.H)) (wt : X.H × X.H → ℝ) (v : Fin N × Fin N → X.H → X.H × X.H → ℂ),
    IsOpen U → B ⊆ U → (∀ p ∈ S, 1 ≤ wt p) → (∀ i, IsWeightedSmooth U B S wt (v i)) →
    IsWeightedSmooth U B S (fun p => wt p ^ D) (fun y p => MvPolynomial.eval (fun i => v i y p) P)

theorem norm_fderiv_dete_le_one_add_norm_pow {Dd : ℕ} (hDd : EvP X (ArtinGaloisProofs.GindikinIntegralSplit.detPolynomial N) Dd) {B₀ : Set X.H} (hB : IsCompact B₀)
    (hBc : B₀ ⊆ X.cone) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B₀, ∀ x' : X.H,
      ‖fderiv ℝ (fun y => ∏ σ : X.Φ, (hm (y σ)).det) x'‖ ≤ C * (1 + ‖x'‖) ^ (∑ _σ : X.Φ, Dd) ∧
      ‖fderiv ℝ (fun y => ((X.detProduct₂ y : ℝ) : ℂ)) x'‖ ≤ C * (1 + ‖x'‖) ^ (∑ _σ : X.Φ, Dd) := by
  obtain ⟨hent, -, -⟩ := translation_parameter_bounds X hB hBc
  have hU : IsOpen (univ : Set X.H) := isOpen_univ
  have hBU : ({0} : Set X.H) ⊆ univ := subset_univ _
  have h1 : ∀ p ∈ B₀ ×ˢ (univ : Set X.H), (1 : ℝ) ≤ 1 + ‖p.2‖ := fun p _ => wt_one X p.2
  have hw0 : ∀ p ∈ B₀ ×ˢ (univ : Set X.H), (0 : ℝ) ≤ (1 + ‖p.2‖) ^ (∑ _σ : X.Φ, Dd) :=
    fun p hp => pow_nonneg (zero_le_one.trans (h1 p hp)) _
  have hf : ∀ σ : X.Φ, IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ) (fun p : X.H × X.H => (1 + ‖p.2‖) ^ Dd)
      (fun z p => MvPolynomial.eval (fun q => hm ((z + p.2) σ) q.1 q.2) (ArtinGaloisProofs.GindikinIntegralSplit.detPolynomial N)) :=
    fun σ => hDd univ {0} (B₀ ×ˢ univ) (fun p => 1 + ‖p.2‖) (fun q z p => hm ((z + p.2) σ) q.1 q.2) hU hBU h1
      (fun q => hent σ q.1 q.2)
  have hP := cl_prod hU hBU h1 Finset.univ (fun _ => Dd) (fun σ _ => hf σ)
  have hR := cl_prod hU hBU h1 Finset.univ (fun _ => Dd) (fun σ _ => cl_re hU hBU (hf σ))
  obtain ⟨C1, hC1, b1⟩ := tr_fd hw0 hP
  obtain ⟨C2, hC2, b2⟩ := tr_fd hw0 hR
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun x hx x' => ⟨?_, ?_⟩⟩
  · have := (b1 (x, x') ⟨hx, mem_univ _⟩ (fun y => ∏ σ : X.Φ, (hm (y σ)).det) x'
      (fun z => by simp only [ArtinGaloisProofs.GindikinIntegralSplit.eval_detPolynomial])).2
    exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2) (hw0 _ ⟨hx, mem_univ _⟩))
  · have := (b2 (x, x') ⟨hx, mem_univ _⟩ (fun y => ((X.detProduct₂ y : ℝ) : ℂ)) x'
      (fun z => by simp only [ArtinGaloisProofs.GindikinIntegralSplit.eval_detPolynomial, dete_eq_prod_det_re, Complex.ofReal_prod])).2
    exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1) (hw0 _ ⟨hx, mem_univ _⟩))

theorem tT_fd {B₀ : Set X.H} (hB : IsCompact B₀) (hBc : B₀ ⊆ X.cone) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B₀, ∀ x' : X.H,
    ‖fderiv ℝ (fun y => ∑ σ, ∑ i, ∑ l, hm (y σ) i l * (hm (x σ))⁻¹ l i) x'‖ ≤ C * (1 + ‖x'‖) := by
  obtain ⟨-, hmul, -⟩ := translation_parameter_bounds X hB hBc
  have hU : IsOpen (univ : Set X.H) := isOpen_univ
  have hBU : ({0} : Set X.H) ⊆ univ := subset_univ _
  have h0 : ∀ p ∈ B₀ ×ˢ (univ : Set X.H), (0 : ℝ) ≤ 1 + ‖p.2‖ := fun p _ => zero_le_one.trans (wt_one X p.2)
  have hS := cl_sum hU hBU h0 Finset.univ fun σ _ => cl_sum hU hBU h0 Finset.univ fun i _ => hmul σ i i
  obtain ⟨C, hC, b⟩ := tr_fd h0 hS
  refine ⟨C, hC, fun x hx x' => ?_⟩
  exact (b (x, x') ⟨hx, mem_univ _⟩ _ x' (fun z => by simp only [Matrix.mul_apply])).2

end ArtinGaloisProofs.z6ker
