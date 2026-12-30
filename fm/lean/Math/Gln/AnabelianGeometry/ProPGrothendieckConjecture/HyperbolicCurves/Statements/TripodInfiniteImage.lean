import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.CyclicSubgroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def TripodInfiniteImageDescends : Prop := ∀ (P : Set ℕ) (K K' : Type) [Field K] [CharZero K] [Field K'] (p : ℕ) [Fact p.Prime], IsGaloisOverSubPadic p K' → (K →+* K') → HasTripodInfiniteImage P K' → HasTripodInfiniteImage P K
def ForAllPadicLieExtensions (T : ℕ → Prop → Prop → Prop) : Prop := ∀ (p d : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Field K] [Algebra k K] [IsGalois k K] (ρ : (K ≃ₐ[k] K) →* GL (Fin d) ℤ_[p]),
  p ≠ 2 → Continuous ρ → Function.Injective ρ → T p (HasTripodInfiniteImage {p} K) (FiniteDimensional k K)
def PadicLieExtensionInfiniteImage : Prop := ForAllPadicLieExtensions fun _ i _ => i
def ML' : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllPadicLieExtensions fun p _ f => p = q → f
end ProPGrothendieck.HyperbolicCurves
