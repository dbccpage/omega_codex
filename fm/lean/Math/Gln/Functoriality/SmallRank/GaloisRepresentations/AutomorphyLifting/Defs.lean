import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.IrreducibleReductionStatement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation
structure IsDefiniteUnitaryBaseField (l N : ℕ) (K : Fld) : Prop where
  fd : Fd K
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧
    ∃ P' : Ideal Zb, P'.IsMaximal ∧ (l : Zb) ∈ P' ∧ ¬ Same (kp K) P P'
  q : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ (N + 1) ^ 2 ≤ GaloisComparison.qq K P
  d : N + 4 ≤ Module.finrank ℚ K
variable {l n : ℕ} [Fact l.Prime]
def UnrAe (K : Fld) (R : Rep n (Ol l)) : Prop := ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R
def HasFiniteInertiaImageAwayFromEll (K : Fld) (R : Rep n (Ol l)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, R g = 1
structure IsPolarisedLift (K : Fld) (R r : Rep n (Ol l)) : Prop where
  rep : IsRep (Gal K) R
  pol : Pol (kp K) K (eps l) (gen R)
  iso : Iso (Gal K) (red R) (red r)
  ae : UnrAe K R
  big : Big K (red R)
def LocalGlobalCompatibleAwayFromEll {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)) : Prop :=
  Pol (kp K) K (eps l) (gen R) ∧ ∀ P hP, (l : Zb) ∉ P →
    (Sph π P → UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf n) P hP)) ∧ (Spl K P → (∀ X, IsUnlinkedPrincipalSeries π P X → InT ι K P R X) ∧
      ∀ ξ : Fin n → BaseChangeAndInduction.Chr (pt K P hP), (∀ i, Continuous (ξ i)) →
        supp (clP π P hP) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) → (∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) →
        (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1) ∧ ∀ g : (pt K P hP).W,
          ι (gen R g).val.trace = ∑ i, WeilDeligneTheory.chQ (pt K P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (n : ℂ)) / 2)) g)

def GaloisRepresentationExistsOddRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)), Odd n → Fd K →
  IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → (∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) ∧
    ∀ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → LocalGlobalCompatibleAwayFromEll π ι R
def CrystallineWeightZeroOddRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (R : Rep n (Ol l)),
  Rg π → π.Wt 0 → IsDefiniteUnitaryBaseField l n K → IsAttachedIntegerExponent π ι (hf n) R → Irr (Gal K) (red R) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P → TameTaylorWilesSystems.Box n (n - 1) K P R

def MinimalLiftingOddRank : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R'
  (T₁ : Finset (Ideal Zb)), Known K ι π' R' ∅ → IsDefiniteUnitaryBaseField l a K → Big K (red R') → GreenbergWilesCohomology.Reps (kp K) T₁ →
  (∀ P ∈ T₁, (l : Zb) ∈ P) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp K) P' P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)) ∧
  ∀ R, Tgt K R R' ∅ → (∀ P ∈ T₁, simB PadicHodge.D a l K P R R') → ∃ π, Out ι π' π R ∅ ∅ ∅
def IharaAvoidanceParahoricOddRank : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a), Known K ι π' R' ∅ → IsDefiniteUnitaryBaseField l a K → Lrg C l K →
  Y.Ok K ∅ (red R') → Big K (red R') →
  (∀ (b : Bool) R, Tgt K R R' (Y.U K) → (∀ P : Ideal Zb, P.IsMaximal → Y.S K b P R) →
    (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) →
    ∃ π, Out ι π' π R ∅ (Y.U K) ∅ ∧ Y.Lev ι b π) ∧
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), IsLift E (Gal K) (red R') (maximalIdeal A.R) r →
      Pol (kp K) K (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ Y.U K → (l : Zb) ∉ P → Unram K P r) →
      (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ P ∈ Y.T) →
        Lim (loc K P) (red R') A r (Y.S K false P)) →
      ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i)

def AutomorphyLiftingOddPrimeRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)), n.Prime → n ≠ 2 → l ≠ n → Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedIntegerExponent π ι (hf n) r → IsPolarisedLift K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R (eta l n)) →
  ∃ π₁ : Cusp K (Fin n), W0 π₁ ∧ IsAttachedIntegerExponent π₁ ι (hf n) R
def LiftB : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r R : Rep n (Ol l)), Odd n → 1 < n → Fd K → Lrg C l K → W0 π →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) → IsAttachedIntegerExponent π ι (hf n) r → IsPolarisedLift K R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P R) →
  ∃ π₁ : Cusp K (Fin n), W0 π₁ ∧ IsAttachedIntegerExponent π₁ ι (hf n) R
def TowerDescentOddRank : Prop := ∀ (l n e : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K'] ι
  (π' : Cusp K' (Fin n)) (R : Rep n (Ol l)), Odd n → 1 < n → Fd K → FieldTower₃ K K' → IsUnitaryConjSelfDual π' → π'.IsRegularAlgebraic → IsRep (Gal K) R →
  UnrAe K R → IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R) → Irr (Gal K') (gen R) → IsAttachedIntegerExponent π' ι e R →
  ∃ π : Cusp K (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsWeakBaseChangeOf π π' ∧ IsAttachedIntegerExponent π ι e R ∧ (π'.Wt 0 → π.Wt 0)
end AutomorphyLifting
