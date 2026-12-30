import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

def Closed {O σ : Type} [CommRing O] (I : Ideal (Ser O σ)) : Prop :=
  ∀ f : Ser O σ, (∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (ψ : Ser O σ →ₐ[O] B) [IsLocalHom ψ],
    I ≤ RingHom.ker ψ → ψ f = 0) → f ∈ I

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

def WClosedHead : Prop :=
  ∀ (S : D.K.Lev) (b : ℕ), b + 2 * D.b ≤ k →
    Closed (J₂ O k S b) ∧ Closed (J₂ O k S (k + 1 + b)) ∧
    ∀ e, Closed (J₃ O k S b 1 e) ∧ Closed (J₃ O k S (k + 1 + b) (-1) e)

def WDomSplitHead : Prop :=
  ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k →
    (sat (wAll O k S b ⊔ Ideal.span {βW O k}) (centre O k 𝔶 S b)).comap (solutionInclusion O k) ≤ (split D b k).locus 𝔶 S ∧
    (sat (wAll O k S (k + 1 + b) ⊔ Ideal.span {βW O k}) (centre O k 𝔶 S (k + 1 + b))).comap (solutionInclusion O k) ≤
      (split D (k + 1 + b) k).locus 𝔶 S

def WDomFlagHead : Prop :=
  ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k → ∀ e : ℕ,
    (sat (wAll O k S b ⊔ Ideal.span {aE O k 1 e}) (centre O k 𝔶 S b)).comap (solutionInclusion O k) ≤ twoFlags 𝔶 S b e ∧
    (sat (wAll O k S (k + 1 + b) ⊔ Ideal.span {aE O k (-1) e}) (centre O k 𝔶 S (k + 1 + b))).comap (solutionInclusion O k) ≤
      sat (((blk D b).locus 𝔶 S).comap (turn O D _ e) ⊔ (blk D (k + 1 + b)).locus 𝔶 S) ((tied D b).locus 𝔶 S)

end ArtinAllFieldsProofs.TwoFlagLocus
