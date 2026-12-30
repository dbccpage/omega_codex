import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.PadicRank

set_option autoImplicit false

open scoped NumberField

namespace ArtinGaloisProofs.b1_rank2

def UnitsOff : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (p : 𝓞 K) ∉ v.asIdeal →
  ∀ f : (v.adicCompletion K)ˣ → ℚ_[p], (∀ x y, f (x * y) = f x + f y) → Continuous f →
  ∀ x : (v.adicCompletion K)ˣ, Valued.v (x : v.adicCompletion K) = 1 → f x = 0

def UnitsAt : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
  ∃ (n : ℕ) (w : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (u : ∀ j, ((w j).adicCompletion K)ˣ),
    n ≤ Module.finrank ℚ K ∧ (∀ j, Valued.v ((u j : (w j).adicCompletion K)) = 1) ∧
    ∀ f : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ → ℚ_[p],
      (∀ v x y, f v (x * y) = f v x + f v y) → (∀ v, Continuous (f v)) → (∀ j, f (w j) (u j) = 0) →
      ∀ v, (p : 𝓞 K) ∈ v.asIdeal → ∀ x : (v.adicCompletion K)ˣ, Valued.v (x : v.adicCompletion K) = 1 → f v x = 0

end ArtinGaloisProofs.b1_rank2
