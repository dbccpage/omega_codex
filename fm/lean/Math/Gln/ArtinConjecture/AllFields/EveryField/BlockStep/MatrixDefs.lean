import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
variable (p : ℕ) (ι₀ ι k O : Type) [Field k] [CommRing O] [Algebra k O]

structure Table where
  h : ℕ
  (v₀ : ι₀ → Matrix (Fin h) (Fin h) k) (θ₀ : ι₀ → k) (v : ι → Matrix (Fin h) (Fin h) O) (θ : ι → O)
  lift : ι₀ → ι
  const : ∀ ν, v (lift ν) = (v₀ ν).map (algebraMap k O) ∧ θ (lift ν) = algebraMap k O (θ₀ ν)
  (𝒯₀ 𝒯 : Set ι₀) (own : Set ι) (e e₀ : List ι₀ →₀ k)
  le : 𝒯₀ ⊆ 𝒯 ∩ lift ⁻¹' own
  idem : IsIdem p v₀ θ₀ 𝒯 e
  idem₀ : IsIdem p v₀ θ₀ 𝒯₀ e₀
  span : ∀ ν ∈ own, (v ν, θ ν) ∈ Submodule.span O ((fun a => (v (lift a), θ (lift a))) '' 𝒯₀)
  ℓ : ι →₀ k
  support_subset₂ : ↑ℓ.support ⊆ own
  unit : IsUnit (evalLetters id θ ℓ)
  (Z Za Zσ : own)

variable {p ι₀ ι k O} (t : Table p ι₀ ι k O)

def Table.z {A 𝔄 : Type*} [Semiring 𝔄] [SMul A 𝔄] (f : k → A) (op : ι → 𝔄) : 𝔄 :=
  evalWords f (op ∘ t.lift) t.e * evalWords f (op ∘ t.lift) t.e₀ * evalLetters f op t.ℓ ^ (p - 1) * evalWords f (op ∘ t.lift) t.e

structure Table.Zero (s γ : O) : Prop where
  Z : t.θ t.Z = s
  Za : IsUnit (t.θ t.Za)
  Zσ : Associated (t.θ t.Zσ) γ
  reg : evalWords id (t.v ∘ t.lift) t.e * t.v t.Z * evalWords id (t.v ∘ t.lift) t.e ∣ evalWords id (t.v ∘ t.lift) t.e * t.v t.Z

end ArtinAllFields.EF.BlockStep₂
