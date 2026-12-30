import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical Real
noncomputable section
namespace ArtinGaloisProofs.StandardLevelGamma
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.HeckeEigenStandardLevel ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)

def rebase {K : Type} [Field K] [NumberField K] {N : ℕ} (X X₀ : Setup K N) (hΦ : X.Φ = X₀.Φ) : Setup K N :=
  ⟨X.pos, X₀.Φ, (by intro σ; rw [← hΦ]; exact X.typ σ), X.k, X.anti, (by intro σ i; rw [← hΦ]; exact X.crit σ i),
    X.d, X.ξ, X.hw, X.U, X.opn, X.cptU, X.neat, X₀.q, X₀.q', X₀.b₀, X₀.b₂⟩

theorem card_half {K : Type} [Field K] [NumberField K] {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ))
    (Φ : Finset E) (hΦ : ∀ σ, σ ∈ Φ ↔ e.symm (ComplexEmbedding.conjugate (e σ)) ∉ Φ) :
    Φ.card = Module.finrank ℚ K / 2 := by
  set c : E → E := fun σ => e.symm (ComplexEmbedding.conjugate (e σ)) with hcdef
  have hcc : ∀ σ, c (c σ) = σ := by
    intro σ; simp only [hcdef, Equiv.apply_symm_apply]
    rw [ComplexEmbedding.involutive_conjugate K (e σ)]; simp
  have hinj : Function.Injective c := fun a b h => by rw [← hcc a, h, hcc b]
  have himg : Φ.image c = Φᶜ := by
    ext σ; simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨τ, hτ, rfl⟩; exact (hΦ τ).1 hτ
    · intro h; refine ⟨c σ, ?_, hcc σ⟩; rw [hΦ (c σ)]; show c (c σ) ∉ Φ; rw [hcc σ]; exact h
  have h1 : (Φ.image c).card = Φ.card := Finset.card_image_of_injective _ hinj
  have h2 : Φ.card + Φᶜ.card = Fintype.card E := Finset.card_add_card_compl Φ
  have h3 : Fintype.card E = Module.finrank ℚ K := by
    rw [Fintype.card_congr e, NumberField.Embeddings.card]
  rw [← himg, h1] at h2
  omega

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ginv (s : ℂ) : ℂ := ∏ σ : X.Φ, ((2 * Real.pi * I) ^ (N * (N - 1) / 2))⁻¹ * ∏ i, (Gamma (s + (X.k σ i : ℤ)))⁻¹

theorem gammaFactorInv_eq (s : ℂ) : ginv X s = (X.gam s)⁻¹ := by
  unfold ginv Setup.gam; rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun σ _ => ?_; rw [mul_inv, Finset.prod_inv_distrib]

theorem differentiable_gammaFactorInv : Differentiable ℂ (ginv X) := by
  unfold ginv
  apply Differentiable.fun_finsetProd; intro σ _
  apply Differentiable.const_mul
  apply Differentiable.fun_finsetProd; intro i _
  exact differentiable_one_div_Gamma.comp (differentiable_id.add_const _)

theorem gam_ne_zero (s : ℂ) (hs : 0 < s.re) : X.gam s ≠ 0 := by
  unfold Setup.gam
  rw [Finset.prod_ne_zero_iff]; intro σ _
  refine mul_ne_zero (pow_ne_zero _ ?_) ?_
  · have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  · rw [Finset.prod_ne_zero_iff]; intro i _
    apply Gamma_ne_zero_of_re_pos
    have h1 : 1 ≤ X.k σ i := (X.crit σ i).2 σ.2
    simp only [add_re, intCast_re]
    have : (1 : ℝ) ≤ (X.k σ i : ℝ) := by exact_mod_cast h1
    linarith
end

end ArtinGaloisProofs.StandardLevelGamma
