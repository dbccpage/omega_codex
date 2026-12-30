import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.EtaleCohomology
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.Statement

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite CharactersWithLocalConditions PadicHodge
namespace PerfectRingCohomology
noncomputable section
namespace CechResolutionComparison
def cs {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (M : ModuleCat.{0} Λ) (U : Y.Etale) (m : M) :
    ((EtaleCohomologyTheory.cst Λ Y).obj M).obj.obj (op U) :=
  (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M)).app (op U) m
variable {p : ℕ} [Fact p.Prime]
def Char (α : AlT p) : Prop := ∀ {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) {φ₀ : R₀ →+* Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) (n : ℕ),
  ∃ (_ : (EtaleSheafToFunctor.Phi f J ℤ_[p]).Additive) (_ : PreservesFiniteLimits (EtaleSheafToFunctor.Phi f J ℤ_[p]))
    (_ : PreservesFiniteColimits (EtaleSheafToFunctor.Phi f J ℤ_[p]))
    (u : ZZ (TestObjectOverScheme ι f) ⟶ (EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (EtaleCohomologyTheory.one ℤ_[p] _))
    (w : (EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (cZ p _ n) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n)),
    (∀ i x, α f J i n x = (Ext.mk₀ u).comp ((x.mapExactFunctor (EtaleSheafToFunctor.Phi f J ℤ_[p])).comp
      (Ext.mk₀ w) (add_zero i)) (zero_add i)) ∧
    (∀ c U s, u.app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) =
      EtaleSheafToFunctor.cls J ℤ_[p] (EtaleCohomologyTheory.one ℤ_[p] _) U s (ULift.up (cs (ModuleCat.of ℤ_[p] ℤ_[p]) U (1 : ℤ_[p])))) ∧
    ∀ c U s (m : ZMod (p ^ n)), w.app c (EtaleSheafToFunctor.cls J ℤ_[p] (cZ p _ n) U s (ULift.up (cs (EtaleSheafToFunctor.ZModPowModule p n) U m))) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) m)
end CechResolutionComparison
def T.Eta (p : ℕ) [Fact p.Prime] : Prop := T.TopClassNotTorsion p → ∀ α : AlT p, CechResolutionComparison.Char α → TopClassCompatible α
end
end PerfectRingCohomology
