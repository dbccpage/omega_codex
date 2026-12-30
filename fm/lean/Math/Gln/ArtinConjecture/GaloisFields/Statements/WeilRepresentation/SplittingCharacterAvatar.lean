import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.SplittingCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGalois.UnitaryWeilRepresentation

def padicAvatarOfWeight {p : ℕ} [Fact p.Prime] (j : ℂ →+* ℂ_[p]) {K : Type} [Field K] [NumberField K] (μ : HeckeCharacter₂ K) (wt : Emb K → ℤ)
    (e : Emb K → FiniteAdeles₇ K →+* ℂ_[p]) (z : (FiniteAdeles₇ K)ˣ) : ℂ_[p] :=
  j (μ.χ (ofFin z) : ℂ) * ∏ σ, (e σ z.1) ^ (wt σ)

def SplittingCharacterAvatar : Prop := ∀ (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k]
  (c : K ≃+* K) (ck : k ≃+* k) (a : k →+* K) (Φ₀ : Set (k →+* ℂ)), p ≠ 2 → (∃ ζ : k, IsPrimitiveRoot ζ p) →
  (∀ x, c (c x) = x) → IsCMConj ck → (∀ x, c (a x) = a (ck x)) → UnrOut ck p → IsCMType Φ₀ →
  ∀ j : ℂ →+* ℂ_[p], ∃ μ : HeckeCharacter₂ K, IsKudlaSplittingCharacter p K c (fun σ => if σ.comp a ∈ Φ₀ then 1 else 0) μ ∧
    ∀ e : Emb K → FiniteAdeles₇ K →+* ℂ_[p], IsPadicAdelicExtension j e → ∀ z : (FiniteAdeles₇ K)ˣ,
      ‖padicAvatarOfWeight j μ (fun σ => if σ.comp a ∈ Φ₀ then 1 else 0) e z - 1‖ < 1

def SplittingCharacterAvatarOfTeichmuller : Prop := SplittingCharacterExists → SplittingCharacterAvatar

end ArtinGalois.UnitaryWeilRepresentation
