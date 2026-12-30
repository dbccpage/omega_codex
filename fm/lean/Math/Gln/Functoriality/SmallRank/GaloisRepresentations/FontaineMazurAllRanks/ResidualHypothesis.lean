import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X

def ResidualTwistRationalModel : Prop := ∀ (N n p f a : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (L : Fld)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ), 3 ≤ n → n < N → p ≠ 2 → n < p → 0 < a → a ∣ f → 2 * n * n.totient * a ∣ f → 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1 →
  F ≤ L → Fd L → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) → (Even n → SymPol F r) →
  (∀ g ∈ Gal F, C.Fix (p ^ a) (red r g).val) → IsRep (Gal L) (c1 ψp) →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
    eps p g ^ (N - n - 1) * (((ψp g : Ol p) : Ql p) * ((ψp (s * g * s⁻¹) : Ol p) : Ql p)) = 1) →
  ResidualRepHypothesesFq N n p (p ^ f) L (red (TensorProductLifting.tw r ψp)) → ResidualModelDetPower N n p (p ^ f) L (red (TensorProductLifting.tw r ψp))

end DworkFamily.FontaineMazurAllRanks
