import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.PairValue
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

variable (S) in
def mu₂ {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
    (Ω : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ) (α β : Pole p (F.Idx N)) : E.𝔸 Λ := mu F s S Λ (fun k => mu F (!s) S Λ (fun k' => Ω (k, k')) β) α

variable (N)

theorem pair_over (hS : S.IsUniv) (h : ℕ) : ∃ r, ∀ Ω : _ → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω ∈ base N F h →
    ∀ α β, (mu₂ F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β).Over r r := ArtinAllFieldsProofs.AnalyticPairing.pair_over' F s hS h

theorem pair_value (hS : S.IsUniv) (h : ℕ) : ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → ∃ u : ℤ → ℂ_[p]ˣ, ∀ W m D, ∀ g ∈ Vec.cpt K N, IsBox F h W →
    (∀ σ, (N : ℤ) + D σ ≤ integerWeights y.1.χ σ) → ∀ Ω : _ → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω = W.indicator (fun k => monom m D (k.1 * g * k.2)) → ∀ α β,
    E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu₂ F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β) y.2 = u (∑ σ, (∑ i, ∑ j, (m σ i j : ℤ) - N * D σ)) *
      tn F s (fun k => tn F (!s) (fun k' => algebraMap _ ℂ_[p] (Ω (k, k'))) y.1 β) y.1 α := ArtinAllFieldsProofs.AnalyticPairing.pair_value' F s hS h

end ArtinAllFields.EF.An
