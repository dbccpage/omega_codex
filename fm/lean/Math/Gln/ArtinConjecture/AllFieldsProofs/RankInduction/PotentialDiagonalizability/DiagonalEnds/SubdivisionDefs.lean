import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.UnbrokenChains
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def stSub {𝒦 E 𝒦' E' : PadicCoeffField p} {N d : ℕ} (b : SgK 𝒦 E × Fin d ≃ SgK 𝒦' E') (st : Fin N → SgK 𝒦 E × ℕ) :
    Fin (N * d) → SgK 𝒦' E' × ℕ := fun k => (b ((st k.divNat).1, k.modNat), (st k.divNat).2)

def wSub {E E' : PadicCoeffField p} (hE : E ≤ E') {N d : ℕ} (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) :
    SpecialFibreComponents E' → Fin (N * d) → Equiv.Perm (Fin n) := fun ψ k => w (ψ.comp (inc hE)) k.divNat
structure SplittingBaseChangeData {B B₁ : Base p} {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁]
    (X : DistinguishedElementData B.𝒦 E) (X₁ : DistinguishedElementData B₁.𝒦 E₁) (hEE : E ≤ E₁) (hK : B.𝒦 ≤ B₁.𝒦) {d : ℕ}
    (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁) : Prop where
  M : B₁.M = B.M
  u : X₁.u = B₁.x
  emb : ∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ
  j : ∀ τ c, (X₁.j (b (τ, c))).comp (inc hEE) = X.j τ
  onto : Function.Surjective fun ψ : SpecialFibreComponents E₁ => ψ.comp (inc hEE)
  S : X.S ≤ X₁.S
  prod : ∀ τ, ∃ v : (IntegersTensorAinf E₁)ˣ, v.val ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ B₁.x ∧ (v⁻¹).val ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ B₁.x ∧
    tensorAinfInclusion hEE (X.ξ τ) = v.val * ∏ c, X₁.ξ (b (τ, c))
end ArtinAllFieldsProofs.PotentialDiagonalisability
