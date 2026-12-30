import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.BalancedWeights
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev}

theorem poor_of_provenance_of_rich (D : Num F) {A Λ O : Type} [CommRing A] [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ]
    [IsDomain Λ] [ArtinSoluble.CA.IsCNL A] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {n : ℕ} {P : GPt F n Λ} {e : Eig (n + 1) S Λ} (φ : A →+* Λ)
    [IsLocalHom φ] (inj : Function.Injective φ) (dp : S.IsDeep) (rep : IsRep S P) (of : e.BelongsTo₂ P)
    {𝔷 : Ideal A} [𝔷.IsPrime] (h0 : (p : A) ∉ 𝔷) (η : ∀ v i, e.η v i ∈ φ '' 𝔷) {k : F.Prime → Fin (n + 1) → ℤ}
    (sp : D.Spaced k) (gap : ∀ v, Wild v → ∀ i j, i < j → if up v then k v j + 2 ≤ k v i else k v i + 2 ≤ k v j)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i, P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (hrp : RichPoorBalancedWeight D S n k) (e₂ : Eig (n + 1) S O) (pv : IsClassicalPointOrigin φ 𝔷 e e₂) (sm₂ : e₂.Small) (η₂ : e₂.η = 0) (hw₂ : e₂.HasWt k)
    (r₂ : D.MultiplicityLowerBound e₂ ⊥) : D.MultiplicitySumUpperBound ⊤ e₂ ⊥ ∧ D.MultiplicitySumUpperBound ⊥ e₂ ⊥ := by
  obtain ⟨ι, ie, hinj, bal⟩ := classicalPoint_exists_balancedWeight D φ inj dp rep of h0 η sp gap wt e₂ pv sm₂ η₂ hw₂
  exact hrp O e₂ dp sm₂ η₂ hw₂ r₂ ι ie hinj bal

end ArtinAllFieldsProofs.ClassicalPointWeights
