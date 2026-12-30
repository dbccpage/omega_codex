import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Defs
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Defs

namespace ArthurParameters.Cut
open RamanujanBound Variety

class GoodAveraging : Prop where
  out {k : Type} [Field k] [IsAlgClosed k] [Countable k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p] {P : Variety k}
    [P.Projective] [P.Integral] {Γ Ω H : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : P.Covering Γ) (𝒞 : Colours Ω) [𝒞.Invariant Γ] [D.IsLamination 𝒞] [IsSymmetric 𝒞 Γ] {ρ : Representation ℂ Γ H} (weak : WeaklyContained 𝒞 ρ)
    (B : P.Params) [B.Good D.I] : B.Regular → ∀ z ∈ D.Z, (∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) →
    ∀ ζ : D.Test ρ, B.theta ζ = 0 → D.against ρ z ζ = 0

end ArthurParameters.Cut
