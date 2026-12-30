import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CohomologicalEigenvalue.GammaFactorNonvanishing
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical Real
noncomputable section
namespace ArtinGaloisProofs.StandardLevelGamma
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.HeckeEigenStandardLevel ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)

theorem gam_zero {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E]
    (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (hΦ : ∀ σ, σ ∈ Φ ↔ e.symm (ComplexEmbedding.conjugate (e σ)) ∉ Φ)
    (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) (hk : ∀ σ i, 1 ≤ 𝒱.wt i + k σ ↔ σ ∈ Φ)
    (hXΦ : ∀ σ, e σ ∈ X.Φ ↔ σ ∈ Φ) (hXk : ∀ σ i, X.k (e σ) i = 𝒱.wt i + k σ) :
    X.gam 0 = (2 * π * I) ^ low K N * ((∏ σ ∈ Φ, 𝒱.fact (k σ) : ℕ) : ℂ) := by
  have hmap : X.Φ = Φ.map e.toEmbedding := by
    ext τ; obtain ⟨σ, rfl⟩ := e.surjective τ
    rw [hXΦ σ]; exact (Finset.mem_map' e.toEmbedding).symm
  unfold Setup.gam
  rw [Finset.prod_coe_sort X.Φ (fun σ => (2 * (Real.pi : ℂ) * I) ^ (N * (N - 1) / 2) * ∏ i, Gamma (0 + (X.k σ i : ℂ)))]
  rw [hmap, Finset.prod_map]
  simp only [Equiv.coe_toEmbedding, hXk]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, card_half e Φ hΦ]
  unfold low; rw [Nat.choose_two_right]
  congr 1
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun σ hσ => ?_
  unfold ArtinSoluble.L.Loc.Weight.fact
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : 1 ≤ 𝒱.wt i + k σ := (hk σ i).2 hσ
  have h2 : (((𝒱.wt i + k σ - 1).toNat : ℤ) : ℂ) = ((𝒱.wt i + k σ - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  have h3 : ((𝒱.wt i + k σ : ℤ) : ℂ) = ((𝒱.wt i + k σ - 1).toNat : ℂ) + 1 := by
    rw [← Int.cast_natCast, h2]; push_cast; ring
  rw [zero_add, h3, Gamma_nat_eq_factorial]

end ArtinGaloisProofs.StandardLevelGamma
