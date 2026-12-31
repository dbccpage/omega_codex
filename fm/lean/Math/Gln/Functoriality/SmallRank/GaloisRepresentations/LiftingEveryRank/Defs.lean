import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
export RankTwoModularityLifting.LI (Res)
section forms
variable {K : Fld} [NumberField K] {n : ℕ}
def hp (π : Cusp K (Fin n)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) : ℂ[X] :=
  ((AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map fun α => X - C ((GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) * α)).prod
abbrev hf (n : ℕ) : ℤ := (n - 1 : ℕ)
variable {l : ℕ} [Fact l.Prime]
def IsAttachedHalfExponent (π : Cusp K (Fin n)) (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) : Prop :=
  IsRep (Gal K) R ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P R (hp π e P hP)
structure Rg (π : Cusp K (Fin n)) : Prop where
  one : 1 < n
  fd : Fd K
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  ra : π.IsRegularAlgebraic
  gd : Gd π
structure Known (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π' : Cusp K (Fin n)) (R' : Rep n (Ol l)) : Prop where
  two : l ≠ 2
  one : 1 < n
  bf : IsDefiniteUnitaryBaseField l n K
  w0 : W0 π'
  att : IsAttachedHalfExponent π' ι (hf n) R'
  sph : ∀ P : Ideal Zb, P.IsMaximal → Sph π' P
  irr : Irr (Gal K ⊓ Gal (cyc l)) (red R')
  pol : Pol (kp K) K (eps l) (gen R')
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R'
def Out (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (U : Set (Ideal Zb)) : Prop :=
  W0 π ∧ IsAttachedHalfExponent π ι (hf n) R ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π P
end forms
def At : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (e : ℤ) (R : Rep n (Ol l)),
  (∀ e' : ℤ, e = 2 * e' → (IsAttachedHalfExponent π ι e R ↔ PolarisedDeformation.IsAttachedIntegerExponent π ι e' R)) ∧ (0 < n → π.Unitary → IsAttachedHalfExponent π ι e R →
  (∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), K ≤ K' → (IsWeakBaseChangeOf π π' ↔ IsAttachedHalfExponent π' ι e R)) ∧
  (∀ (η : AutomorphicRepresentationsGL.Hecke K) (e' : ℤ) (θ : G → (Ol l)ˣ), IsAttachedHalfExponent η.cusp ι e' (c1 θ) → IsAttachedHalfExponent (π.tw η) ι (e + e') (TensorProductLifting.tw R θ)) ∧
  (∀ (c : ℤ) (θ : G → (Ol l)ˣ), (∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) → IsAttachedHalfExponent π ι (e + 2 * c) (TensorProductLifting.tw R θ)) ∧
  (∀ R', IsAttachedHalfExponent π ι e R' → (∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly) ∧
    (Irr (Gal K) (gen R) → Iso (Gal K) (gen R) (gen R')) ∧
    (Irr (Gal K) (red R) → ∃ X : GL (Fin n) (Ol l), ∀ g ∈ Gal K, R' g = cj X R g)) ∧
  (∀ R', IsRep (Gal K) R' → Iso (Gal K) (gen R) (gen R') → IsAttachedHalfExponent π ι e R') ∧
  (∀ π' : Cusp K (Fin n), π'.Unitary → IsAttachedHalfExponent π' ι e R → π' = π) ∧
  ∀ (K' : Fld) [NumberField K'], FieldTower₃ K K' → Irr (Gal K') (gen R) → ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π')
variable {l n : ℕ} [Fact l.Prime]
def LocalGlobalCompatibleEveryRank {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)) : Prop :=
  Pol (kp K) K (eps l) (gen R) ∧ ∀ P hP, (l : Zb) ∉ P →
    (Sph π P → UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf n) P hP)) ∧ (Spl K P → (∀ X, IsUnlinkedPrincipalSeries π P X → InT ι K P R X) ∧
      ∀ ξ : Fin n → BaseChangeAndInduction.Chr (pt K P hP), (∀ i, Continuous (ξ i)) →
        supp (clP π P hP) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) → (∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) →
        (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1) ∧ ∀ g : (pt K P hP).W,
          ι (gen R g).val.trace = ∑ i, WeilDeligneTheory.chQ (pt K P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (n : ℂ)) / 2)) g)

def GaloisRepresentationExistsEveryRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)), 0 < n → Fd K →
  IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → (∃ R : Rep n (Ol l), IsAttachedHalfExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) ∧
    ∀ R : Rep n (Ol l), IsAttachedHalfExponent π ι (hf n) R → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → LocalGlobalCompatibleEveryRank π ι R
def CrystallineWeightZeroEveryRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (R : Rep n (Ol l)),
  Rg π → π.Wt 0 → IsDefiniteUnitaryBaseField l n K → IsAttachedHalfExponent π ι (hf n) R → Irr (Gal K) (red R) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P → TameTaylorWilesSystems.Box n (n - 1) K P R

def MinimalLiftingEveryRank : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R'
  (T₁ : Finset (Ideal Zb)), Known K ι π' R' → Big K (red R') → GreenbergWilesCohomology.Reps (kp K) T₁ →
  (∀ P ∈ T₁, (l : Zb) ∈ P) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp K) P' P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)) ∧
  ∀ R, Tgt K R R' ∅ → (∀ P ∈ T₁, simB PadicHodge.D a l K P R R') → ∃ π : Cusp K (Fin a), Out ι π R ∅
def IharaAvoidanceParahoricEveryRank : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a), Known K ι π' R' → Lrg C l K →
  Y.Ok K ∅ (red R') → Big K (red R') →
  (∀ (b : Bool) R, Tgt K R R' (Y.U K) → (∀ P : Ideal Zb, P.IsMaximal → Y.S K b P R) →
    (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) →
    ∃ π : Cusp K (Fin a), Out ι π R (Y.U K) ∧ Y.Lev ι b π) ∧
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), IsLift E (Gal K) (red R') (maximalIdeal A.R) r →
      Pol (kp K) K (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ Y.U K → (l : Zb) ∉ P → Unram K P r) →
      (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ P ∈ Y.T) →
        Lim (loc K P) (red R') A r (Y.S K false P)) →
      ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i)

def LiftB : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r R : Rep n (Ol l)), 1 < n → Fd K → Lrg C l K → W0 π →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P R) →
  ∃ π₁ : Cusp K (Fin n), W0 π₁ ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def TowerDescentEveryRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K'] ι
  (π' : Cusp K' (Fin n)) (R : Rep n (Ol l)), 1 < n → Fd K → FieldTower₃ K K' → IsUnitaryConjSelfDual π' → π'.IsRegularAlgebraic → IsRep (Gal K) R →
  UnrAe K R → Pol (kp K) K (eps l) (gen R) → Irr (Gal K') (gen R) → IsAttachedHalfExponent π' ι (hf n) R →
  ∃ π : Cusp K (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsWeakBaseChangeOf π π' ∧ IsAttachedHalfExponent π ι (hf n) R ∧ (π'.Wt 0 → π.Wt 0)
end AutomorphyLifting.E
