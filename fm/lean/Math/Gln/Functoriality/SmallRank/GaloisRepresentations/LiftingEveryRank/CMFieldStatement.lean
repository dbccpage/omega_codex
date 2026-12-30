import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
def AutomorphyLiftingStepCM : Prop := ∀ (l n u : ℕ) (a : ℤ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r R : Rep n (Ol l)), 1 < n → Odd u → ¬ l ∣ n * u → 2 * a = (n - 1) * (1 - u) →
  IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧
    PadicHodge.D.dR n l K P R fun _ => (Multiset.range n).map fun j : ℕ => a + u * j) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def AutomorphyLiftingSplitCM : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K]
  (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (r R : Rep n (Ol l)), 1 < n → Lrg C l K → W0 π →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P R) →
  ∃ π₁ : Cusp K (Fin n), W0 π₁ ∧ IsAttachedHalfExponent π₁ ι (hf n) R
namespace T
def BiquadraticDescent : Prop := ∀ (l n u : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ)
  (r : Rep n (Ol l)) (B₀ : Finset (AutomorphicTensorProduct.Pl F)), 1 < n → IsRep (Gal F) r → Pol (kp F) F (eps l) (gen r) →
  (∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ HasArithmeticProgressionWeights π u ∧
    IsAttachedHalfExponent π ι (hf n) r) → ∃ π : Cusp F (Fin n), IsUnitaryConjSelfDual π ∧ HasArithmeticProgressionWeights π u ∧ IsAttachedHalfExponent π ι (hf n) r
def UpF : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ)
  (π : Cusp F (Fin n)) (r R : Rep n (Ol l)), 1 < n → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift F R r →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → Fd Q.k ∧ F ≤ Q.k ∧ IsPolarisedLift Q.k R r ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal Q.k) ∧
    ∃ π' : Cusp Q.k (Fin n), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ IsAttachedHalfExponent π' ι (hf n) r ∧ (π.Wt 0 → π'.Wt 0) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P → Sph π' P
end T
end AutomorphyLifting.E
