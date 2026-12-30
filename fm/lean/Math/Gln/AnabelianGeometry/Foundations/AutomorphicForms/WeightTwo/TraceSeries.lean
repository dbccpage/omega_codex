import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def HasHolomorphicTraceSeries (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (r : W →* GL (Fin 2) ℤ_[2]) : Prop :=
  ∃ (N : ℕ) (x : Ideal (𝓞 (Fx W')) → Qb), N ≠ 0 ∧ 4 ∣ N ∧ IsMultiplicativeSystem W' N x ∧ IsRationalFrobeniusTrace W W' r N x ∧
    ∀ 𝔞 : Ideal (𝓞 (Fx W')), IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W'))}) → ∃ M : ℕ, M ≠ 0 ∧
      HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W') M) (fun _ => 2) (HilbertQuasimodularForms.ev (sr W' x 0 𝔞 N))

def N2d : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∀ (W' W'' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] [NumberField (Fx W'')],
    RealQuadraticChain W W' → W'' ≤ W' → W''.relIndex W' = 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W'' → HasHolomorphicTraceSeries W W'' r → HasHolomorphicTraceSeries W W' r

def N2e : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (S : Set (ValuationSubring ℚ))
  (r : W →* GL (Fin 2) ℤ_[2]), NP W S r → HasHolomorphicTraceSeries W W r → ArisesFromEllipticCurve W r

end RealQuadraticModularity
end G
end PadicSections
