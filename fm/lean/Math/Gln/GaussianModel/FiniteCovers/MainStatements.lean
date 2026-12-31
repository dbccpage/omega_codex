import Gln.GaussianModel.FiniteCovers.Assembly.LinearQuotients
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Defs

namespace FiniteCoverTheory.FiniteCoverConverse
open GaussianFoundations GaussianFoundations.SlidingFunctions Filter FiniteCoverTheory.Join

class NoLegs : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {ι} (R : Rep Z) :
    IsInfinite S.E.toCover ι → R.IsAlgebraic (ι.comp toWeil) → R.a = 0 → (Set.range R.ρ).Finite

class PureIntegers : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {ι} {R : Rep Z} :
    IsInfinite S.E.toCover ι → R.IsAlgebraic (ι.comp toWeil) → WeilOn S.E.toCover R

class EveryPrime : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} [Linear Z'] {S : Stage L Z} {ι} {q : Z.Hom Z'} {Λ : Local Z'} {R : Rep Z'} :
    IsInfinite S.E.toCover ι → TrueClasses S Λ q → Λ.ι = q.1.comp (ι.comp toWeil) → R.IsAlgebraic Λ.ι →
      ∃ E : Subfield ℂ, NumberField E ∧ ∀ p ∈ Λ.good, ∀ z, Λ.IsPower p z → WeilAt R E z

class HasInfinite : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) : ∃ ι, IsInfinite S.E.toCover ι

class HasCompanions : Prop where
  galois {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {R : Rep Z} {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ}
    [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : WeilOn S.E.toCover R → (∀ z, z ∈ R.H ↔ S.T.galois z ∈ k.fixingSubgroup) →
      ∃ r : k.fixingSubgroup →ₜ* GL (Fin R.d) (PadicAlgCl ℓ), ∀ᶠ p : Nat.Primes in cofinite, (∀ σ, σ.1 ∈ Motives.inertia p → r σ = 1) ∧
        ∀ z, S.T.InClass p z → ∀ (n : ℕ) σ, σ.1 = S.T.galois (z ^ n) → (r σ).1.charpoly.map (j : PadicAlgCl ℓ →+* ℂ) = (R.Θ (z ^ n)).charpoly
  motive {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {R : Rep Z} {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ}
    [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) : WeilOn S.E.toCover R → (∀ z, z ∈ R.H ↔ S.T.galois z ∈ k.fixingSubgroup) →
      (IsIrreducible fun x => (R.ρ x).1) → ∃ (V : System k ℓ) (U : Motive V j), U.HasWeight R.a ∧ ∀ᶠ p in cofinite,
        ∀ z, S.T.InClass p z → ∀ (n : ℕ) σ, σ.1 = S.T.galois (z ^ n) → R.tr (z ^ n) = (U.ρ σ).trace

class Converse : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {ι} {R : Rep Z} :
    IsInfinite S.E.toCover ι → WeilOn S.E.toCover R → R.IsAlgebraic (ι.comp toWeil)

end FiniteCoverTheory.FiniteCoverConverse
