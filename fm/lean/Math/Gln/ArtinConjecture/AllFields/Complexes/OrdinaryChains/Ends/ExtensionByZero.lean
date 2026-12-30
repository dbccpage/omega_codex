import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EndDefs
noncomputable section
namespace ArtinAllFields.Cx.Side
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool) (π : Submodule R (GA K n → W)) (χ : (Af K)ˣ →* Rˣ) (𝓘 : Types)

abbrev endPart : OrdinaryCoefficientSystem (n + 1) K R W := X.rel (coef S (cong p K _) (X.ind S π χ)) (X.allow S (step n 𝓘 {!b})) (X.allow S (step n 𝓘 .univ))

def endIn (Ψ : OrdinaryCoefficientSystem (n + 1) K R W) : (X.ends S π χ 𝓘 {b}).Ch →ₗ[R] Ψ.Ch :=
  Classical.epsilon fun F => ∀ x, F ((X.endPart S b π χ 𝓘).map _ id id x) = (X.endPart S b π χ 𝓘).map Ψ id id x

end ArtinAllFields.Cx.Side
