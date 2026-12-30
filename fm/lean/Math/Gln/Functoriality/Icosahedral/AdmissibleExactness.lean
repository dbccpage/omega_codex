import Gln.Functoriality.Icosahedral.ProjectiveImageA5
import Gln.Functoriality.Icosahedral.PatchingDescent
import Gln.Functoriality.Icosahedral.StrongArtinAdmissibleStatement
import Gln.Functoriality.Icosahedral.StrongArtinExactStatement
open NumberField Filter MeasureTheory
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂ Sol PrimeCyclicTowerLe)
open CMBaseChange (Unr Sys LocalBaseChangeRelation heckeCharIsobaric)
open IcosahedralArtin.A (BaseChangeInputs AllR IcosahedralFields IsIrreducibleNonsoluble orderModFixingSubgroup valueByOrder fo IsPrimitiveRootOfFrobeniusOrder IsAutomorphicRankTwo IsAdjointTypeGL3 adT res symmetricSquareEulerFactor LowRankUnitarySumFacts NormFromSatakeQuotients QuinticAuxiliaryCondition D2 NBt FieldProperties Res Gen A5EmbedsInPGL2 TateLiftingIcosahedral IrreducibleCharactersInRing)
open IcosahedralArtin.Cv (ArchFE5 InfinitesimalCharacterZeroFamily PureTensorGauge CauchySchwarzConvergenceZero CauchySchwarzConvergenceTwo ArchimedeanEquationOfGlobal CuspidalTypeSupercuspidal ConverseTheoremGL5)
open RankinSelbergTheory (ArchimedeanGL₃)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
structure New : Prop where
  baseChangeStatement₂ : CyclicBaseChange.E.TotallyComplexBase.BCs
  tpw : ∀ (K : Fld) [NumberField K], SolubleTowers.Adm K → SolubleTowers.TPw K
  fld : CyclicBaseChange.E.TotallyComplexBase.TowersOverBase
def AdmissibleSelfDualDescent : Prop := ∀ (k : Fld) [NumberField k] (A : Cusp k (Fin 3)) (a : AutomorphicTensorProduct.Pl k → ℂ) (f : ℂ → ℂ), A.Unitary → A.dual = A →
  (∀ v, (A.loc v).Sph ∧ sat (A.loc v) = {a v, 1, (a v)⁻¹} ∧ ‖a v‖ = 1) → (∃ v, a v = 1) →
  Differentiable ℂ f → RankinSelbergTheory.Poly f → f 1 ≠ 0 →
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : AutomorphicTensorProduct.Pl k => (symmetricSquareEulerFactor (a v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s / (s - 1))) →
  ∃ π₁ π₂ : Cusp k (Fin 2), π₁.Unitary ∧ π₂.Unitary ∧
    ∀ᶠ v in cofinite, tens (sat (π₁.loc v)) (sat (π₂.loc v)) = {a v, 1, 1, (a v)⁻¹}
def AdmissibleCuspFormGL5 : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [Fact (SolubleTowers.Adm k)],
  ∃ P : Cusp k (Fin 5), P.Unitary ∧ ∀ τ, P.inf τ = Multiset.replicate 5 0
def AdmissibleArchimedeanEquationGL5GL2 : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [Fact (SolubleTowers.Adm k)] (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)), l.IsAddHaarMeasure →
  ∃ (𝒲 : Set (ArchimedeanGL₃ k 5 → ℂ)) (C : ℂ), C ≠ 0 ∧ (∀ ω : Hecke k, (∀ x, ω.χ (x, 1) = 1) → TotallyRealFunctoriality.WhittakerFamily (n := 4) ω 𝒲) ∧
    ∀ τ : Cusp k (Fin 2), τ.Unitary → ∃ e u l' z, ∃ α : ℝ, RankinSelbergTheory.Ind τ e u l' z ∧ (∀ v, τ.parC v = Finset.univ.val.map fun i => (l' v i, z v i)) ∧
      0 ≤ α ∧ α < 1 / 2 ∧ ContinuousOn (ArchimedeanWhittakerTheory.TateGammaProduct (n := 5) 0 0 0 e l' (u, z)) {s | α < s.re ∧ s.re < 1 - α} ∧
      ArchFE5 l 𝒲 τ α fun s => C * ArchimedeanWhittakerTheory.TateGammaProduct (n := 5) 0 0 0 e l' (u, z) s
def AdmissibleUnramifiedTower : Prop := AllR fun F _ ρ => SolubleTowers.Adm F → ∃ (k : Fld) (_ : NumberField k) (n : ℕ), IsTotallyComplex k ∧ PrimeCyclicTowerLe n F k ∧
  ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal F, (g : G) ∈ Ine P → (g : G) ∈ Gal k → ∃ c : ℂ, ρ g = c • 1
def AdmissibleQuinticInduction : Prop := ∀ (k L K : Fld) [NumberField k] [IsTotallyComplex k] [Fact (SolubleTowers.Adm k)] [NumberField L] [NumberField K] (h : k ≤ K) (ψ : Hecke K),
  GalOver k L → Unr k L → K ≤ L → k.relfinrank K = 5 → UH ψ → IsOfFinOrder ψ.χ → (∀ w, SphI (heckeCharIsobaric ψ) w) →
  (∀ v, (CMBaseChange.inducedEulerFactor h (heckeCharIsobaric ψ) v).coeff 5 = -1) →
  ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h (heckeCharIsobaric ψ) A
def AllG (P : ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ), IcosahedralFields k ρ → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [Fact (SolubleTowers.Adm k)] (ρ : Gal k →* Mat 2 ℂ) (I : IcosahedralFields k ρ), IsIrreducibleNonsoluble ρ → Unr k I.L → P k ρ I
def AdmissibleFormsOfRankFourFive : Prop := AllG fun k _ _ I => ∃ P4 P5 : CF k, P4.rk = 4 ∧ P5.rk = 5 ∧
  Chf k (fun g => valueByOrder 4 0 1 (-1) (orderModFixingSubgroup I.L g)) ∧ MatchesAlmostEverywhere₂ {P4} (fun g => valueByOrder 4 0 1 (-1) (orderModFixingSubgroup I.L g)) ∧
  Chf k (fun g => valueByOrder 5 1 (-1) 0 (orderModFixingSubgroup I.L g)) ∧ MatchesAlmostEverywhere₂ {P5} fun g => valueByOrder 5 1 (-1) 0 (orderModFixingSubgroup I.L g)
def Rest : Prop := AllG fun k _ _ I => ∃ A B : CF k, A ≠ B ∧ A.rk + B.rk = 6 ∧ ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 ∧
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) ∧
  ∀ P hP, SphI {A, B} (PolarisedDeformation.pt k P hP).v ∧ SolubleTowers.MatchesSatakeAt {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) P hP
def AdmissibleBothRankThree : Prop := AllG fun k _ _ I => ∀ A B : CF k, A.rk + B.rk = 6 → ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 →
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) → A.rk = 3
def S4 : Prop := AllG fun k _ _ I => ∃ (A B : Cusp k (Fin 3)) (a b : AutomorphicTensorProduct.Pl k → ℂ), IsAdjointTypeGL3 A a ∧ IsAdjointTypeGL3 B b ∧ IsPrimitiveRootOfFrobeniusOrder I a ∧ IsPrimitiveRootOfFrobeniusOrder I b ∧
  ∀ P hP, fo k I.L P = 5 → a (PolarisedDeformation.pt k P hP).v + (a (PolarisedDeformation.pt k P hP).v)⁻¹ ≠ b (PolarisedDeformation.pt k P hP).v + (b (PolarisedDeformation.pt k P hP).v)⁻¹
def SymL : Prop := AllG fun k _ _ I => ∀ a, IsPrimitiveRootOfFrobeniusOrder I a → (∃ v, a v = 1) ∧ (∀ v, ‖a v‖ = 1) ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ f 1 ≠ 0 ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : AutomorphicTensorProduct.Pl k => (symmetricSquareEulerFactor (a v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s / (s - 1))
def AdmissibleAdjointSquare : Prop := AllG fun k _ _ I => ∀ A a, IsAdjointTypeGL3 A a → IsPrimitiveRootOfFrobeniusOrder I a → ∃ π : CF k, π.rk = 2 ∧ π.f.Unitary ∧
  ∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}
def AdmissibleBaseChangeDoubleCharacter : Prop := AllG fun k _ ρ I => ∀ a (π : CF k), IsPrimitiveRootOfFrobeniusOrder I a → π.rk = 2 → π.f.Unitary →
  (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}) → ∃ (π₀ : CF k) (A' : Isob I.L), π₀.rk = 2 ∧ π₀.f.Unitary ∧
    (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π₀} v = {x, a v * x}) ∧ WBC I.gal.1 {π₀} A' ∧ MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch ρ)
def PinB : Prop := AllG fun k _ ρ I => ∀ a (π : CF k) (A' : Isob I.L), IsPrimitiveRootOfFrobeniusOrder I a → π.rk = 2 → π.f.Unitary →
  (∀ᶠ v in cofinite, ∃ x : ℂ, x ≠ 0 ∧ satI {π} v = {x, a v * x}) → WBC I.gal.1 {π} A' → MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch ρ) →
  MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) ∨ ∃ B : Finset ℕ, ∀ P hP, Off B P → fo k I.L P = 5 →
    a (PolarisedDeformation.pt k P hP).v + (a (PolarisedDeformation.pt k P hP).v)⁻¹ ≠ adT ρ (Phi k P)
def Good : Prop := AllG fun _ _ ρ _ => IsAutomorphicRankTwo ρ
def AdmissibleDescentStep : Prop := AllR fun k _ ρ => ∀ (k' : Fld) [NumberField k'] d s σ η (C : CycExt k k' d s σ η), d.Prime → SolubleTowers.Adm k → SolubleTowers.Adm k' →
  IsAutomorphicRankTwo (res C.le ρ) → IsAutomorphicRankTwo ρ
def AdmissibleInfinitesimalCharacterZero₂ : Prop := ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ) (π : CF k), SolubleTowers.Adm k → HasFiniteLevel₅ ρ → MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) →
  ∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate 2 0
def All2 : Prop := AllR fun k _ ρ => SolubleTowers.Adm k → IsAutomorphicRankTwo ρ
def AdmissibleArtinAutomorphy : Prop := ∀ (F : Fld) [NumberField F] (N : ℕ) (r : Gal F →* Mat N ℂ) (M : Subgroup (Gal F)), SolubleTowers.Adm F → HasFiniteLevel₅ r → Irred r →
  (∃ L : Fld, FiniteDimensional ℚ L ∧ ∀ g : Gal F, (g : G) ∈ Gal L → g ∈ M) → (fun g => (r g).trace) ∈ Gen (Gal F) M →
  ∃ π : CF F, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch r) ∧ ∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate N 0
def ExF : Prop := ∀ (F : Fld) [NumberField F] (N : ℕ) (ρ : Gal F →* Mat N ℂ) (π : CF F), SolubleTowers.Adm F → HasFiniteLevel₅ ρ → MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) →
  ∀ v, ∃ V : WeilDeligneRep₂ F (ptV F v).P ℂ N, V.N = 0 ∧ (∀ w (g : Gal F), (g : G) = w.1 → V.ρ w = ρ g) ∧ π.f.par (ptV F v) = V.par
def ExI : Prop := ∀ (F : Fld) [NumberField F] (N : ℕ) (ρ : Gal F →* Mat N ℂ) (π : CF F), HasFiniteLevel₅ ρ → MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) →
  (∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate N 0) →
  (∀ (w : RP F) (c : Gal F), IsConjAt F w.1 c → ∃ a b : ℕ, a + b = N ∧ (ρ c).trace = (a : ℂ) - b ∧
    π.f.parR w = Multiset.replicate a (.inl (false, 0), 0) + Multiset.replicate b (.inl (true, 0), 0)) ∧
  ∀ w : CP F, π.f.parC w = Multiset.replicate N (0, 0)
def TArch5 : Prop := ArchimedeanWhittakerTheory.MbX → AdmissibleCuspFormGL5 → InfinitesimalCharacterZeroFamily → PureTensorGauge → Cv.G2 → CauchySchwarzConvergenceZero → CauchySchwarzConvergenceTwo → ArchimedeanEquationOfGlobal → AdmissibleArchimedeanEquationGL5GL2
def AdmissibleTowerReduction : Prop := BaseChangeInputs → New → FieldProperties → AdmissibleUnramifiedTower
def AdmissibleQuinticInductionReduction : Prop := BaseChangeInputs → New → LowRankUnitarySumFacts → NBt → CuspidalTypeSupercuspidal → AdmissibleArchimedeanEquationGL5GL2 → ConverseTheoremGL5 → AdmissibleQuinticInduction
def AdmissibleRankFourFiveReduction : Prop := BaseChangeInputs → LowRankUnitarySumFacts → QuinticAuxiliaryCondition → AdmissibleQuinticInduction → AdmissibleFormsOfRankFourFive
def TRest : Prop := BaseChangeInputs → New → LowRankUnitarySumFacts → QuinticAuxiliaryCondition → AdmissibleFormsOfRankFourFive → Rest
def AdmissibleRankThreeTheorem : Prop := BaseChangeInputs → New → LowRankUnitarySumFacts → NormFromSatakeQuotients → QuinticAuxiliaryCondition → D2 → AdmissibleFormsOfRankFourFive → AdmissibleBothRankThree
def AdmissibleQuinticStepReduction : Prop := BaseChangeInputs → LowRankUnitarySumFacts → D2 → Rest → AdmissibleBothRankThree → S4
def TSymL : Prop := BaseChangeInputs → LowRankUnitarySumFacts → AdmissibleFormsOfRankFourFive → SymL
def TPi2 : Prop := BaseChangeInputs → LowRankUnitarySumFacts → NormFromSatakeQuotients → SymL → AdmissibleSelfDualDescent → AdmissibleAdjointSquare
def AdmissibleDoubleCharacterTheorem : Prop := BaseChangeInputs → New → LowRankUnitarySumFacts → NormFromSatakeQuotients → D2 → AdmissibleBaseChangeDoubleCharacter
def TPinB : Prop := BaseChangeInputs → New → LowRankUnitarySumFacts → D2 → PinB
def TGood : Prop := BaseChangeInputs → S4 → AdmissibleAdjointSquare → AdmissibleBaseChangeDoubleCharacter → PinB → Good
def AdmissibleDescentStepReduction : Prop := BaseChangeInputs → New → LowRankUnitarySumFacts → FieldProperties → Res → AdmissibleDescentStep
def AdmissibleInfinitesimalCharacterTheorem : Prop := BaseChangeInputs → New → LowRankUnitarySumFacts → AdmissibleInfinitesimalCharacterZero₂
def TAll2 : Prop := BaseChangeInputs → FieldProperties → Res → AdmissibleUnramifiedTower → Good → AdmissibleDescentStep → All2
def TEnd : Prop := BaseChangeInputs → SolubleTowers.ContragredientTransport → SolubleTowers.ModelsInAlgClosure → SolubleTowers.NonNormal → AdmissibleInfinitesimalCharacterZero₂ → All2 → StrongArtinStatements.StrongArtinRankTwoAdmissible
def AdmissibleArtinAutomorphyReduction : Prop := BaseChangeInputs → New → SolubleTowers.VirtualIrreducibleCuspidal → SolubleTowers.VAg → SolubleTowers.InfCharTensorAdmissible → SolubleTowers.ArtinInfinityTypeOfMatching → SolubleTowers.N.StrongArtinAdmissible → AdmissibleInfinitesimalCharacterZero₂ → All2 → AdmissibleArtinAutomorphy
def AdmissibleProjectiveImageA5Theorem : Prop := BaseChangeInputs → SolubleTowers.ContragredientTransport → SolubleTowers.ModelsInAlgClosure → A5EmbedsInPGL2 → TateLiftingIcosahedral → IrreducibleCharactersInRing → AdmissibleArtinAutomorphy → StrongArtinStatements.StrongArtinA5Admissible
def ExactnessAtFinitePlaces : Prop := BaseChangeInputs → SupercuspidalCorrespondenceExists → SolubleTowers.N.ExactTransferSolubleClosure → SolubleTowers.N.LocalExtensionGlobalisation → TotallyRealFunctoriality.SmallExponentRigidity → ExF
def ExactnessAtInfinitePlaces : Prop := BaseChangeInputs → ArchimedeanWhittakerTheory.HeckeInfinityTypesDense → ExI
def TExact : Prop := BaseChangeInputs → SolubleTowers.ArtinInfinityTypeOfMatching → SolubleTowers.N.StrongArtinAdmissible → A5EmbedsInPGL2 → TateLiftingIcosahedral → IrreducibleCharactersInRing → AdmissibleInfinitesimalCharacterZero₂ → All2 → AdmissibleArtinAutomorphy → ExF → ExI → StrongArtinStatements.StrongArtinRankTwoExact ∧ StrongArtinStatements.StrongArtinA5Exact
end IcosahedralArtin.B
