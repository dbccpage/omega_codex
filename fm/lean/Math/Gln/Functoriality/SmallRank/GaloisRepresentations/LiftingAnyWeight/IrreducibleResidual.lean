import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.Q
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

structure LiftingHypothesesIrreducible {l n : ℕ} [Fact l.Prime] (K : Fld) (R r : Rep n (Ol l)) : Prop where
  rep : IsRep (Gal K) R
  pol : Pol (kp K) K (eps l) (gen R)
  iso : AutomorphyLiftingStatement.Iso (Gal K) (red R) (red r)
  ae : UnrAe K R
  irr : Irr (Gal K ⊓ Gal (cyc l)) (red R)

def AnyWeightLiftingIrreducible : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K]
  (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), C < l → 1 < n → ¬ l ∣ 2 * n →
  IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → LiftingHypothesesIrreducible K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R

def MonodromyLiftingIrreducible : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K]
  (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), C < l → 1 < n →
  n * n < (Gal (cyc l)).relIndex (Gal K) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → LiftingHypothesesIrreducible K R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R

namespace IrreducibleLiftingCorollaries
theorem liftingHypotheses_of_irreducible {n C l : ℕ} [Fact l.Prime] (hC : ∀ (l : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)),
    C < l → FiniteDimensional ℚ K → IsRep (Gal K) R → Irr (Gal K ⊓ Gal (cyc l)) (red R) → PolarisedDeformation.Big K (red R))
    {K : Fld} [NumberField K] {R r : Rep n (Ol l)} (hl : C < l) (h : LiftingHypothesesIrreducible K R r) : AutomorphyLifting.IsPolarisedLift K R r :=
  ⟨h.rep, h.pol, h.iso, h.ae, hC l K R hl inferInstance h.rep h.irr⟩
end IrreducibleLiftingCorollaries

theorem anyWeightLiftingIrreducible_of_bigImage (hB : BigImageOfIrreducible) : AnyWeightLiftingIrreducible := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun l _ K _ _ ι π r R h _ h1 => absurd h1 (by omega)⟩
  obtain ⟨C, hC⟩ := hB n hn
  exact ⟨C, fun l _ K _ _ ι π r R h hl h1 h2 h3 h4 h5 h6 h7 h8 =>
    AutomorphyLifting.X.liftWFMain l n K ι π r R h h1 h2 h3 h4 h5 (IrreducibleLiftingCorollaries.liftingHypotheses_of_irreducible hC hl h6) h7 h8⟩

theorem monodromyLiftingIrreducible_of_bigImage (hB : BigImageOfIrreducible) : MonodromyLiftingIrreducible := by
  intro n
  obtain ⟨C₁, h₁⟩ := AutomorphyLifting.X.liftMFMain n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun l _ K _ _ ι π r R h _ h1 => absurd h1 (by omega)⟩
  obtain ⟨C₂, h₂⟩ := hB n hn
  exact ⟨max C₁ C₂, fun l _ K _ _ ι π r R h hl h1 h2 h3 h4 h5 h6 h7 =>
    h₁ l K ι π r R h (lt_of_le_of_lt (le_max_left _ _) hl) h1 h2 h3 h4 h5
      (IrreducibleLiftingCorollaries.liftingHypotheses_of_irreducible h₂ (lt_of_le_of_lt (le_max_right _ _) hl) h6) h7⟩

end AutomorphyLifting.Q
