import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
namespace LogicalSkeleton
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison MaassForm LocalLiftingRing
structure Core (D : LocalLiftingRing.PH) (X : TensorProductLifting.Model) : Prop where
  laws : Laws D
  kisinCrystallineQuotientRing : CrystallineQuotientRingExists D
  is : ∀ m h h2, HasConcreteFields D (X.W9 m h h2) (X.X m h h2)
  nt : GaloisComparison.NumberTheoryFacts
  lf : LocalFacts X.W
  af : AutFacts X.W
  gf : GalFacts X.W
  serre : GaloisComparison.Serre X.W
  inputs : X.D.Inputs
  l11 : SymmetricPowerDeduction.TwistFamilyLocalParameters X.W
  nine : ∀ m h h2, CompatibilityLocalInputs (X.W9 m h h2)
  nineT : ∀ m h h2, AutomorphyLiftingInputs (X.W9 m h h2) (X.X m h h2)
  own : ∀ m h h2, PotentialDiagonalizabilityInputs (X.W9 m h h2) (X.X m h h2) (X.J m)
  vol : ∀ v₀, GL2QuotientFiniteVolume RatAsTotallyRealField.K {v₀}
  flath : ∀ v₀, FlathGL2 RatAsTotallyRealField.K {v₀}
  spec : ∀ v₀, GL2CuspidalSpectrumDiscrete RatAsTotallyRealField.K {v₀}
  disc : ∀ v₀, GL2CuspidalDiscreteInnerProduct RatAsTotallyRealField.K {v₀}
  sq : SquareIntegrableParameterBounded X.D.R
  real : RealVec X.D

theorem Core.hyp {D : LocalLiftingRing.PH} {X : TensorProductLifting.Model} (c : Core D X) : SymmetricPowerDeduction.Hyp X.W :=
  have l11 := c.l11
  have a := AutomorphicComparison.linkA X.W X.D c.inputs c.lf c.af c.gf l11
  have B : SymmetricPowerDeduction.SelfDualPrimeRankBaseChange X.W := GaloisComparison.galoisComparisonImplication_holds X.W fun m hm h2 => ⟨X.W9 m hm h2, ⟨X.C9 m hm h2⟩,
    thmB_of_automorphyLiftingInputs (liftingRingHypotheses_of_laws c.laws c.kisinCrystallineQuotientRing) (c.is m hm h2) (latticesConnectOverExtension_of_laws c.laws c.kisinCrystallineQuotientRing) (prop72 c.nt.kummer) hm h2 c.nt
      (c.nine m hm h2) (c.nineT m hm h2) (c.own m hm h2)
      (GaloisComparison.lem12Nine X.W m _ hm h2 (X.C9 m hm h2) (GaloisComparison.galoisComparisonOfSerre_holds X.W c.gf c.serre))⟩
  ⟨SymmetricPowerDeduction.main_FieldFacts, c.nt.brauer, c.lf, c.af, c.gf, a.2.1, B, l11,
    GaloisComparison.galoisComparisonOfSerre_holds X.W c.gf c.serre, a.2.2.2⟩

theorem Core.selberg_and_ramanujan {D : LocalLiftingRing.PH} {X : TensorProductLifting.Model} (c : Core D X) :
    (Selberg ∧ Ramanujan) ∧ SelbergMod ∧ RamanujanMod :=
  have H := c.hyp
  have h : Selberg ∧ Ramanujan :=
    ⟨selOf X.W X.D c.disc (realDictionaryOfVector_holds X.W X.D c.vol c.real) (SymmetricPowerDeduction.main_ramanujanSelbergRankTwo H),
      ramOf' c.spec c.flath (AutomorphicComparison.ramConc X.D c.sq (SymmetricPowerDeduction.main_C3 H))⟩
  ⟨h, selbergMod h.1, ramanujanMod h.2⟩
end LogicalSkeleton
