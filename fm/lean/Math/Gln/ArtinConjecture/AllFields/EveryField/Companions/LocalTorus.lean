import Gln.ArtinConjecture.AllFields.EveryField.Companions.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Torus.Main
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

instance : Nonempty (Torus K) := ArtinAllFieldsProofs.TorusCharacters.nonempty_torus
instance : Nonempty (Dir 𝒯 t) := ArtinAllFieldsProofs.TorusCharacters.nonempty_dir

variable (𝒯) in
theorem Torus.ℓ_unit {z : Kˣ} (h : ‖(z : K)‖ = 1) : (𝒯.E.ℓ (𝒯.S.π z)).toAdd = Vec.logNorm (z : K) := ArtinAllFieldsProofs.TorusCharacters.ℓ_unit h
variable (𝒯) in
theorem Torus.isLocal : Blk.IsLocal 𝒯.E (onUnits 𝒯.π) := ArtinAllFieldsProofs.TorusCharacters.isLocal

theorem collisionCount_le_one {ν : Type} [Fintype ν] {w : ν → ℤ} (h : w.Injective) : collisionCount t m w ≤ 1 := ArtinAllFieldsProofs.TorusCharacters.collisionCount_le_one h

variable (𝒯 C) in
theorem Torus.exists_mono : ∃ n : ℕ, 0 < n ∧ ∀ k : Emb p K → ℤ, ∑ σ, k σ = 0 → ∃ χ : Chars 𝒯.G C, ∀ z, χ (𝒯.S.π z) = algebraMap _ C (Blk.mono (n • k) z) := ArtinAllFieldsProofs.TorusCharacters.exists_mono (C : Type)

variable (𝒯) in
theorem Torus.exists_desc (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (δ : K.fixingSubgroup →* Λ) (c : IsCont Λ δ) (one : ∀ g, δ g - 1 ∈ maximalIdeal Λ) {k : ℤ}
    (wt : ∀ s : Blk.weil K, Blk.deg s.1 = 0 → δ (weilToGalois s) = padicIntHom p Λ ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k)) : ∃ η : 𝒯.G →* Λˣ, ∀ g, η (𝒯.π g) = δ g :=
  ArtinAllFieldsProofs.TorusCharacters.exists_desc (by have : 7 ≤ p := Fact.out; omega) δ c one wt

variable (𝒯) in
theorem Torus.exists_comp (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) {V : MatRep K.fixingSubgroup (Fin N) C} {w} (o : IsOrd V w) (one : ∀ g, ‖V g ⊤ ⊤ - 1‖ < 1)
    {𝔰} (h : 𝔰 ∉ cmType K t) (b : ℤ) : ∃ (m : _) (γ : Path 𝒯 t C m), (∀ σ ∈ cmType K t, b ≤ m σ) ∧ High t m w ∧ IsComp t m 𝔰 (w 0) ∧
    ∀ s, γ.χ (𝒯.π (weilToGalois s)) * V (weilToGalois s) ⊤ ⊤ = algebraMap _ C (Blk.mono (m · + w ⊤) (recip s)) :=
  ArtinAllFieldsProofs.TorusCharacters.exists_comp mu o one h b

end ArtinAllFields.EF.Companions₂
