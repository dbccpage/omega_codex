import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

def WRepHead : Prop :=
  ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b b₀ : ℕ, b + 2 * D.b ≤ k → (b₀ = b ∨ b₀ = k + 1 + b) →
    IsNoetherianRing (Ser O (WCo D k) ⧸ wAll O k S b₀) ∧
    ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (ψ : Ser O (WCo D k) →ₐ[O] B) [IsLocalHom ψ],
      wCore O k S ≤ RingHom.ker ψ →
        WPt k S (Sol.of fun s => ψ (Ser.X O (.inl s))) (ψ (βW O k)) (ψ (τW O k))
          fun v g => .of fun i l => ψ (Ser.X O (.inr (.b v g i l)))

end ArtinAllFieldsProofs.TwoFlagLocus
