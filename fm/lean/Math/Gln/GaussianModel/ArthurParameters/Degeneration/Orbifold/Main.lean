import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.FiniteCover

namespace ArthurParameters.Cut
open RamanujanBound Variety

theorem lefschetz [GoodAveraging] {k : Type} [Field k] [IsAlgClosed k] [Countable k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p]
    {X : Variety k} [IsDomain X.A] {Γ Ω H : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : X.Covering Γ) (𝒞 : Colours Ω) [𝒞.Invariant Γ] [C.IsLamination 𝒞] [IsSymmetric 𝒞 Γ] {ρ : Representation ℂ Γ H}
    (weak : WeaklyContained 𝒞 ρ) : Lefschetz C ρ := Orbifold₂.HardFree.lefschetz p (Orbifold₂.hardFree p weak)

end ArthurParameters.Cut
