import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.ClassicalPointChain
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev}

theorem poor_of_weights_of_richPoorBalancedWeight (D : Num F) {A Λ : Type} [CommRing A] [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ]
    [IsDomain Λ] [ArtinSoluble.CA.IsCNL A] {n : ℕ} {P : GPt F n Λ} {e : Eig (n + 1) S Λ} {φ : A →+* Λ} [IsLocalHom φ]
    (inj : Function.Injective φ) (dp : S.IsDeep) (rep : IsRep S P) (of : e.BelongsTo₂ P) (r : D.MultiplicityLowerBound e ⊥)
    {𝔷 : Ideal A} [𝔷.IsPrime] (h0 : (p : A) ∉ 𝔷) (η : ∀ v i, e.η v i ∈ φ '' 𝔷) {k : F.Prime → Fin (n + 1) → ℤ}
    (sp : D.Spaced k) (gap : ∀ v, Wild v → ∀ i j, i < j → if up v then k v j + 2 ≤ k v i else k v i + 2 ≤ k v j)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i, P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (hrp : RichPoorBalancedWeight D S n k) : D.MultiplicitySumUpperBound ⊤ e ⊥ ∧ D.MultiplicitySumUpperBound ⊥ e ⊥ := by
  refine poor_of_weights_of_provenance D φ inj dp rep of r h0 η gap wt ?_
  intro O _ _ _ _ _ _ e₂ pv sm₂ η₂ hw₂ r₂
  exact poor_of_provenance_of_rich D φ inj dp rep of h0 η sp gap wt hrp e₂ pv sm₂ η₂ hw₂ r₂

end ArtinAllFieldsProofs.ClassicalPointWeights
