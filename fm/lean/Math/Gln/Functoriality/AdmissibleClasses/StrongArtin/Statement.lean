import Gln.Functoriality.Icosahedral.AdmissibleExactness
open NumberField Filter MeasureTheory
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.P.V
open IcosahedralArtin
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂ Sol PrimeCyclicTowerLe)
open CMBaseChange (Unr Sys LocalBaseChangeRelation heckeCharIsobaric)
open IcosahedralArtin.A (BaseChangeInputs AllR IcosahedralFields IsIrreducibleNonsoluble orderModFixingSubgroup valueByOrder fo IsPrimitiveRootOfFrobeniusOrder IsAutomorphicRankTwo IsAdjointTypeGL3 adT res symmetricSquareEulerFactor LowRankUnitarySumFacts NormFromSatakeQuotients QuinticAuxiliaryCondition D2 NBt FieldProperties Res Gen A5EmbedsInPGL2 TateLiftingIcosahedral IrreducibleCharactersInRing)
open IcosahedralArtin.Cv (ArchFE5 InfinitesimalCharacterZeroFamily PureTensorGauge CauchySchwarzConvergenceZero CauchySchwarzConvergenceTwo ArchimedeanEquationOfGlobal CuspidalTypeSupercuspidal ConverseTheoremGL5)
open RankinSelbergTheory (ArchimedeanGL₃)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open IcosahedralArtin.B (AdmissibleSelfDualDescent)
variable (𝒜 : Fld → Prop)
def BCs : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L] (h : F ≤ L) (π : CF F), 𝒜 F → π.rk = 2 → π.f.Unitary →
  ∃ A, CyclicBaseChange.E.IsBaseChangeExactAbove h π (SphI {π}) A
structure New : Prop where
  up : ∀ (k K : Fld) [NumberField k] (n : ℕ), 𝒜 k → PrimeCyclicTowerLe n k K → 𝒜 K
  baseChangeStatement₂ : BCs 𝒜
  tpw : ∀ (K : Fld) [NumberField K], 𝒜 K → SolubleTowers.TPw K
  ac : CyclicBaseChange.C.ArthurClozel₂ 𝒜
  fld : CyclicBaseChange.E.TotallyComplexBase.TowersOverBase
def SolubleArtinMatching : Prop := ∀ (F : Fld) [NumberField F] (ρ : Gal F →* Mat 2 ℂ), 𝒜 F → HasFiniteLevel₅ ρ → Irred ρ → Sol ρ → ∃ A : Isob F, MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)
def StrongArtinOverClass : Prop := ∀ (F : Fld) [NumberField F] (N : ℕ) (r : Gal F →* Mat N ℂ) (M : Subgroup (Gal F)), 𝒜 F → HasFiniteLevel₅ r → Irred r →
  (∃ L : Fld, FiniteDimensional ℚ L ∧ ∀ g : Gal F, (g : G) ∈ Gal L → g ∈ M) → (fun g => (r g).trace) ∈ Gen (Gal F) M →
  ∃ π : CF F, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch r)
def CuspFormGL5ConstantInfinityType : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k],
  ∃ P : Cusp k (Fin 5), P.Unitary ∧ ∀ τ, P.inf τ = Multiset.replicate 5 0
def Arch5 : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)), l.IsAddHaarMeasure →
  ∃ (𝒲 : Set (ArchimedeanGL₃ k 5 → ℂ)) (C : ℂ), C ≠ 0 ∧ (∀ ω : Hecke k, (∀ x, ω.χ (x, 1) = 1) → TotallyRealFunctoriality.WhittakerFamily (n := 4) ω 𝒲) ∧
    ∀ τ : Cusp k (Fin 2), τ.Unitary → ∃ e u l' z, ∃ α : ℝ, RankinSelbergTheory.Ind τ e u l' z ∧ (∀ v, τ.parC v = Finset.univ.val.map fun i => (l' v i, z v i)) ∧
      0 ≤ α ∧ α < 1 / 2 ∧ ContinuousOn (ArchimedeanWhittakerTheory.TateGammaProduct (n := 5) 0 0 0 e l' (u, z)) {s | α < s.re ∧ s.re < 1 - α} ∧
      ArchFE5 l 𝒲 τ α fun s => C * ArchimedeanWhittakerTheory.TateGammaProduct (n := 5) 0 0 0 e l' (u, z) s
def TotallyComplexTowerExists : Prop := AllR fun F _ ρ => 𝒜 F → ∃ (k : Fld) (_ : NumberField k) (n : ℕ), IsTotallyComplex k ∧ PrimeCyclicTowerLe n F k ∧
  ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal F, (g : G) ∈ Ine P → (g : G) ∈ Gal k → ∃ c : ℂ, ρ g = c • 1
def QuinticAutomorphicInduction₂ : Prop := ∀ (k L K : Fld) [NumberField k] [IsTotallyComplex k] [Fact (𝒜 k)] [NumberField L] [NumberField K] (h : k ≤ K) (ψ : Hecke K),
  GalOver k L → Unr k L → K ≤ L → k.relfinrank K = 5 → UH ψ → IsOfFinOrder ψ.χ → (∀ w, SphI (heckeCharIsobaric ψ) w) →
  (∀ v, (CMBaseChange.inducedEulerFactor h (heckeCharIsobaric ψ) v).coeff 5 = -1) →
  ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h (heckeCharIsobaric ψ) A
def AllG (P : ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ), IcosahedralFields k ρ → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [Fact (𝒜 k)] (ρ : Gal k →* Mat 2 ℂ) (I : IcosahedralFields k ρ), IsIrreducibleNonsoluble ρ → Unr k I.L → P k ρ I
def IcosahedralRankFourFive : Prop := AllG 𝒜 fun k _ _ I => ∃ P4 P5 : CF k, P4.rk = 4 ∧ P5.rk = 5 ∧
  Chf k (fun g => valueByOrder 4 0 1 (-1) (orderModFixingSubgroup I.L g)) ∧ MatchesAlmostEverywhere₂ {P4} (fun g => valueByOrder 4 0 1 (-1) (orderModFixingSubgroup I.L g)) ∧
  Chf k (fun g => valueByOrder 5 1 (-1) 0 (orderModFixingSubgroup I.L g)) ∧ MatchesAlmostEverywhere₂ {P5} fun g => valueByOrder 5 1 (-1) 0 (orderModFixingSubgroup I.L g)
def Rest : Prop := AllG 𝒜 fun k _ _ I => ∃ A B : CF k, A ≠ B ∧ A.rk + B.rk = 6 ∧ ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 ∧
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) ∧
  ∀ P hP, SphI {A, B} (PolarisedDeformation.pt k P hP).v ∧ SolubleTowers.MatchesSatakeAt {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) P hP
def IcosahedralRankThreeSplitting : Prop := AllG 𝒜 fun k _ _ I => ∀ A B : CF k, A.rk + B.rk = 6 → ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 →
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) → A.rk = 3
def S4 : Prop := AllG 𝒜 fun k _ _ I => ∃ (A B : Cusp k (Fin 3)) (a b : AutomorphicTensorProduct.Pl k → ℂ), IsAdjointTypeGL3 A a ∧ IsAdjointTypeGL3 B b ∧ IsPrimitiveRootOfFrobeniusOrder I a ∧ IsPrimitiveRootOfFrobeniusOrder I b ∧
  ∀ P hP, fo k I.L P = 5 → a (PolarisedDeformation.pt k P hP).v + (a (PolarisedDeformation.pt k P hP).v)⁻¹ ≠ b (PolarisedDeformation.pt k P hP).v + (b (PolarisedDeformation.pt k P hP).v)⁻¹
def SymL : Prop := AllG 𝒜 fun k _ _ I => ∀ a, IsPrimitiveRootOfFrobeniusOrder I a → (∃ v, a v = 1) ∧ (∀ v, ‖a v‖ = 1) ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ f 1 ≠ 0 ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : AutomorphicTensorProduct.Pl k => (symmetricSquareEulerFactor (a v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s / (s - 1))
def AdjointRankTwoDescent : Prop := AllG 𝒜 fun k _ _ I => ∀ A a, IsAdjointTypeGL3 A a → IsPrimitiveRootOfFrobeniusOrder I a → ∃ π : CF k, π.rk = 2 ∧ π.f.Unitary ∧
  ∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}
def PinA : Prop := AllG 𝒜 fun k _ ρ I => ∀ a (π : CF k), IsPrimitiveRootOfFrobeniusOrder I a → π.rk = 2 → π.f.Unitary →
  (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}) → ∃ (π₀ : CF k) (A' : Isob I.L), π₀.rk = 2 ∧ π₀.f.Unitary ∧
    (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π₀} v = {x, a v * x}) ∧ WBC I.gal.1 {π₀} A' ∧ MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch ρ)
def PinB : Prop := AllG 𝒜 fun k _ ρ I => ∀ a (π : CF k) (A' : Isob I.L), IsPrimitiveRootOfFrobeniusOrder I a → π.rk = 2 → π.f.Unitary →
  (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}) → WBC I.gal.1 {π} A' → MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch ρ) →
  MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) ∨ ∃ B : Finset ℕ, ∀ P hP, Off B P → fo k I.L P = 5 →
    a (PolarisedDeformation.pt k P hP).v + (a (PolarisedDeformation.pt k P hP).v)⁻¹ ≠ adT ρ (Phi k P)
def Good : Prop := AllG 𝒜 fun _ _ ρ _ => IsAutomorphicRankTwo ρ
def AutomorphyPrimeCyclicDescent : Prop := AllR fun k _ ρ => ∀ (k' : Fld) [NumberField k'] d s σ η (C : CycExt k k' d s σ η), d.Prime → 𝒜 k → 𝒜 k' →
  IsAutomorphicRankTwo (res C.le ρ) → IsAutomorphicRankTwo ρ
def DegreeTwoAutomorphyOverClass : Prop := AllR fun k _ ρ => 𝒜 k → IsAutomorphicRankTwo ρ
def TArch5 : Prop := ArchimedeanWhittakerTheory.MbX → CuspFormGL5ConstantInfinityType → InfinitesimalCharacterZeroFamily → PureTensorGauge → Cv.G2 → CauchySchwarzConvergenceZero → CauchySchwarzConvergenceTwo → ArchimedeanEquationOfGlobal → Arch5
def TotallyComplexTowerImplication : Prop := BaseChangeInputs → New 𝒜 → FieldProperties → TotallyComplexTowerExists 𝒜
def QuinticInductionImplication : Prop := BaseChangeInputs → New 𝒜 → LowRankUnitarySumFacts → NBt → CuspidalTypeSupercuspidal → Arch5 → ConverseTheoremGL5 → QuinticAutomorphicInduction₂ 𝒜
def RankFourFiveImplication : Prop := BaseChangeInputs → LowRankUnitarySumFacts → QuinticAuxiliaryCondition → QuinticAutomorphicInduction₂ 𝒜 → IcosahedralRankFourFive 𝒜
def TRest : Prop := BaseChangeInputs → New 𝒜 → LowRankUnitarySumFacts → QuinticAuxiliaryCondition → IcosahedralRankFourFive 𝒜 → Rest 𝒜
def RankThreeSplittingImplication : Prop := BaseChangeInputs → New 𝒜 → LowRankUnitarySumFacts → NormFromSatakeQuotients → QuinticAuxiliaryCondition → D2 → IcosahedralRankFourFive 𝒜 → IcosahedralRankThreeSplitting 𝒜
def ImplicationFromRankThree : Prop := BaseChangeInputs → LowRankUnitarySumFacts → D2 → Rest 𝒜 → IcosahedralRankThreeSplitting 𝒜 → S4 𝒜
def SymmetricLiftImplication : Prop := BaseChangeInputs → LowRankUnitarySumFacts → IcosahedralRankFourFive 𝒜 → SymL 𝒜
def AdjointRankTwoDescentImplication : Prop := BaseChangeInputs → LowRankUnitarySumFacts → NormFromSatakeQuotients → SymL 𝒜 → AdmissibleSelfDualDescent → AdjointRankTwoDescent 𝒜
def TPinA : Prop := BaseChangeInputs → New 𝒜 → LowRankUnitarySumFacts → NormFromSatakeQuotients → D2 → PinA 𝒜
def TPinB : Prop := BaseChangeInputs → New 𝒜 → LowRankUnitarySumFacts → D2 → PinB 𝒜
def GoodOfAdjointDescentImplication : Prop := BaseChangeInputs → S4 𝒜 → AdjointRankTwoDescent 𝒜 → PinA 𝒜 → PinB 𝒜 → Good 𝒜
def PrimeCyclicDescentImplication : Prop := BaseChangeInputs → New 𝒜 → LowRankUnitarySumFacts → FieldProperties → Res → AutomorphyPrimeCyclicDescent 𝒜
def DegreeTwoAutomorphyImplication : Prop := New 𝒜 → FieldProperties → Res → TotallyComplexTowerExists 𝒜 → Good 𝒜 → AutomorphyPrimeCyclicDescent 𝒜 → DegreeTwoAutomorphyOverClass 𝒜
end AdmissibleClasses.P.V
