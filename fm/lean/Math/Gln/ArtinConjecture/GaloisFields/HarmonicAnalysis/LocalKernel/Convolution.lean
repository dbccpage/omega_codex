import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.DiagonalValue
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalKernelBound

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

theorem conv_mem (E : ℕ → Submodule ℂ (G → ℂ)) (hE : Monotone E) (hcE : ∀ k, ∀ f ∈ E k, Continuous f)
    (hd : ∀ k, Module.Finite ℂ (E k)) (hinv : ∀ k, ∀ f ∈ E k, ∀ a b, (fun x => f (a * x * b)) ∈ E k)
    (F : G → ℂ) (hF : Continuous F) (k : ℕ) (f : G → ℂ) (hf : f ∈ E k) :
    (fun x => ∫ x', F (x⁻¹ * x') * f x' ∂μ) ∈ E k := by
  obtain ⟨d, e, j, hj, hon, hsp⟩ := exists_orthonormal_basis_adapted_filtration μ E hE hcE hd k
  have hce : ∀ a, Continuous (e a) := fun a => hcE _ _ (hj a).2
  have hrange : E k = Submodule.span ℂ (Set.range e) := by
    rw [hsp k le_rfl]; congr 1; ext x; simp [(hj _).1]
  let c : Fin d → G → ℂ := fun b y => ∫ x'', f (x'' * y) * conj (e b x'') ∂μ
  have hfc := hcE k f hf
  have hcc : ∀ b, Continuous (c b) := by
    intro b
    have hb := hce b
    have := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun y x'' => f (x'' * y) * conj (e b x'')) (s := Set.univ) (by fun_prop) isCompact_univ
    simpa [Measure.restrict_univ] using this
  have hexp : ∀ x y, f (x * y) = ∑ b, c b y * e b x := by
    intro x y
    have h1 : (fun x => f (x * y)) ∈ E k := by simpa using hinv k f hf 1 y
    have hm : (fun x => f (x * y)) ∈ Submodule.span ℂ (Set.range e) := hrange ▸ h1
    exact expand μ e hce hon _ hm x
  have hshift : ∀ x, ∫ x', F (x⁻¹ * x') * f x' ∂μ = ∫ y, F y * f (x * y) ∂μ := by
    intro x
    rw [← integral_mul_left_eq_self (fun x' => F (x⁻¹ * x') * f x') x]
    simp only [inv_mul_cancel_left]
  have key : (fun x => ∫ x', F (x⁻¹ * x') * f x' ∂μ) = ∑ b, (∫ y, F y * c b y ∂μ) • e b := by
    ext x
    rw [hshift x]
    simp_rw [hexp x]
    rw [Finset.sum_apply]
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← integral_mul_const]; congr 1; ext y; ring
    · intro b _
      have h1 := hcc b
      exact intg μ (by fun_prop)
  rw [key]
  exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (hE (hj b).1 (hj b).2))

end ArtinGaloisProofs.LocalKernelBound
