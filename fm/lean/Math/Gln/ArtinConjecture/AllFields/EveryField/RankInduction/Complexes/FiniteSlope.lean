import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory Sh ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : ArtinAllFields.EF.An.Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ)
  {R : ℕ → Type} [∀ n, CommRing (R n)] (nil : ∀ n, IsNilpotent (p : R n)) (j : ∀ (i : StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1) (x : ∀ i : StageIndex₂, V.ι → Fin N → R i.1)
include nil

theorem isSlope_comp (hp : 2 < p) (hN : 2 ≤ N) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c) :
    ∃ b : ℕ, IsSlope p V.set (p ^ b) fun i => CochainComplex.mappingCone (V.toCrit e (x i) 𝒱 k (j i)) := V.isSlope_toCrit 𝒱 k e nil j x hp hN hx

end ArtinAllFields.EF.RankInduction₂.InductionComplexes
