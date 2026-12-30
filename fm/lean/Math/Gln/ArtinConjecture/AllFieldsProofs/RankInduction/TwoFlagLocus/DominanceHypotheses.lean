import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

def DomMin (I c : Ideal (Ser O (WCo D k))) (𝔠 : Ideal (𝒰 O D.K (k + k + 1))) : Prop :=
  (sat I c).comap (solutionInclusion O k) ∈ 𝔠.minimalPrimes

def DomSmooth (I c : Ideal (Ser O (WCo D k))) (𝔠 : Ideal (𝒰 O D.K (k + k + 1))) : Prop :=
  SmoothAt (solutionInclusion O k) 𝔠 (sat I c) (sat I c)

def WDomCases (Φ : Ideal (Ser O (WCo D k)) → Ideal (Ser O (WCo D k)) → Ideal (𝒰 O D.K (k + k + 1)) → Prop) : Prop :=
  ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k →
    (∀ b₀ : ℕ, (b₀ = b ∨ b₀ = k + 1 + b) →
      Φ (wAll O k S b₀ ⊔ Ideal.span {βW O k}) (centre O k 𝔶 S b₀) ((split D b₀ k).all O (k + k + 1) S)) ∧
    ∀ e : ℕ,
      Φ (wAll O k S b ⊔ Ideal.span {aE O k 1 e}) (centre O k 𝔶 S b)
        ((blk D b).locus 𝔶 S ⊔ ((blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e)) ∧
      Φ (wAll O k S (k + 1 + b) ⊔ Ideal.span {aE O k (-1) e}) (centre O k 𝔶 S (k + 1 + b))
        (((blk D b).locus 𝔶 S).comap (turn O D _ e) ⊔ (blk D (k + 1 + b)).locus 𝔶 S)

def WDomMinHead : Prop := WDomCases O D k (DomMin O D k)

def WDomSmoothHead : Prop := WDomCases O D k (DomSmooth O D k)

end ArtinAllFieldsProofs.TwoFlagLocus
