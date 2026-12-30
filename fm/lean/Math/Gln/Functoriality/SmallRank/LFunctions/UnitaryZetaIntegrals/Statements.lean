import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.PureTensorContourShift
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} (m : BorelRadicalQuotientMeasure E n)
  (σ0 : Sigma0 ψ n κ) (ℒ : LT E n)
def Loc : Prop := QuotientIntegralFormula ∧ UnitaryLift.IwasawaPropertiesAll ∧ TWh ∧ TSphOne ∧ FlatFamiliesAll ∧ CasselmanShalikaFamiliesAll ∧ UnitaryLift.SectionPropertiesAll ∧ IntertwiningRationalityAll ∧ OddUnitaryMatrixExpansionAll ∧ LocalZetaIntegralRationalAll ∧ LocalZetaConstantNonzeroAll ∧ ZetaSphericalSectionAll ∧ UnramifiedZetaIntegralAll ∧ UnitaryLift.ExistsGammaFactorAll ∧
  UnitaryLift.LineRestrictionAll ∧ UnramifiedComputationAll ∧ ExtensionByZeroAll ∧ AuxiliaryPlaceVariantAll
section
variable {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (p : UnitaryLift.CuspLocalWhittakerData ψ π) (σ : Rep E n) (S : Finset (V E))
def PartialLFunctionProduct (s : ℂ) : ℂ := ∏' v : {v // v ∉ S}, (UnitaryLift.iL (p.F v) (ℒ.at σ v) fun j => s + 1 / 2 + p.Z v j)⁻¹
def LSd (s : ℂ) : ℂ := ∏' v : {v // v ∉ S}, (UnitaryLift.iLd (p.F v) (ℒ.at σ v) fun j => s + 1 / 2 - p.Z v j)⁻¹
def Off (𝒲 : WMs E n) : Prop := ∀ v ∉ S, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsUnramifiedFamily (p.F v) ∧ ∀ w : Ov v, (π.loc w.1).Sph
end
def DualZetaIntegralTwoExpressions : Prop := ∀ π : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 → ∀ (p : UnitaryLift.CuspLocalWhittakerData ψ π) (S : Finset (V E)) WR FR,
  ArchimedeanSectionOccurs ψ π true FR → ∃ sy Zs : ℂ → ℂ, (∃ X : ℝ, ∀ s : ℂ, s.re < -X → sy s ≠ 0) ∧
  ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → Off ℒ p σ S 𝒲 → ArchimedeanWhittakerOccurs ψ m σ WR →
  ∀ (Λ : ∀ v, FunctionalsOverPlaces (p.F v)) (W : ∀ v : V E, LocalOddUnitary n v → ℂ) (f' : ∀ v, ZZ (p.F v) → LocalEvenUnitary n v → UnitaryLift.FnL n v)
    (Dv : ∀ v, ZZ (p.F v) → ℂ) (k : V E → ℕ) (r : ∀ v, Fin (k v) → ZZ (p.F v) → ℂ)
    (f : ∀ v, Fin (k v) → ZZ (p.F v) → LocalEvenUnitary n v → UnitaryLift.FnL n v),
  (∀ v ∈ S, IsJacquetFunctionalOverPlaces (p.F v) (ψ.at v) (Λ v) ∧ W v ∈ 𝒲 v ∧ UnitaryLift.FlatSec (p.F v) (Λ v) true (f' v) ∧
    (∀ x, f' v (p.Z v) x ∈ UV ψ π true v) ∧ UnitaryLift.IsIntertwiningExpansion₂ (p.F v) (Λ v) true (f' v) (Dv v) (r v) (f v)) →
  ∃ (D II : ℂ → ℂ) (X : ℝ) (Bad : Set ℂ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ II ∧ Bad.Countable ∧
    (∀ s : ℂ, s.re < -X → II s = D s * ArchimedeanZetaIntegral₂ WR FR (-s) * sy s * LSd ℒ p σ S (-s) *
      ∏ v ∈ S, EvenUnitaryZetaIntegral (W v) (f' v fun j => p.Z v j + s)) ∧
    ∀ s : ℂ, X < s.re → s ∉ Bad → II s * ∏ v ∈ S, Dv v (fun j => p.Z v j + s) =
      D s * Zs s * PartialLFunctionProduct ℒ p σ S s * ∏ v ∈ S, ∑ l, r v l (fun j => p.Z v j + s) * EvenUnitaryZetaIntegral (W v) (f v l fun j => p.Z v j + s)
def GammaRatioProductOne : Prop := ∀ σ 𝒲 z σ' 𝒲' z' (π : AutomorphicRepresentationsGL.Cusp E (Fin n)), InT m σ0 σ 𝒲 z → InT m σ0 σ' 𝒲' z' → AutomorphicRepresentationsGL.Cen π.1 0 →
  ∀ (p : UnitaryLift.CuspLocalWhittakerData ψ π) S, Off ℒ p σ S 𝒲 → Off ℒ p σ' S 𝒲' →
  ∀ (Λ : ∀ v, FunctionalsOverPlaces (p.F v)) (a b a' b' : ∀ v, ZZ (p.F v) → ℂ), (∀ v ∈ S, IsJacquetFunctionalOverPlaces (p.F v) (ψ.at v) (Λ v) ∧
    UnitaryLift.IsGamma (p.F v) (Λ v) (𝒲 v) (a v) (b v) ∧ UnitaryLift.IsGamma (p.F v) (Λ v) (𝒲' v) (a' v) (b' v)) →
  (∀ v ∈ S, (∃ s : ℂ, a v (fun j => p.Z v j + s) ≠ 0) ∧ ∃ s : ℂ, a' v (fun j => p.Z v j + s) ≠ 0) ∧
  ∀ s : ℂ, let y : ∀ v, ZZ (p.F v) := fun v j => p.Z v j + s
    ∏ v ∈ S, a v (y v) * UnitaryLift.gN (p.F v) (ℒ.at σ v) (y v) * (b' v (y v) * UnitaryLift.gD (p.F v) (ℒ.at σ' v) (y v)) =
    ∏ v ∈ S, a' v (y v) * UnitaryLift.gN (p.F v) (ℒ.at σ' v) (y v) * (b v (y v) * UnitaryLift.gD (p.F v) (ℒ.at σ v) (y v))
structure ArchimedeanTestVectors where
  u : ∀ w, (σ0.re w).E
  u' : ∀ w, (σ0.re w).E
  kf : ∀ w, IsKFiniteVector₃ (LocalHarmonicAnalysis.ur (σ0.re w)) (u w) ∧ IsKFiniteVector₃ (LocalHarmonicAnalysis.ur (σ0.re w)) (u' w)
abbrev RealUnipotentSubgroup (n : ℕ) : Subgroup (RealOddUnitary n) := OddUnitaryBorelRadical n ℂ
variable {σ0}
def ArchimedeanTestVectors.w (t : ArchimedeanTestVectors σ0) (g : AdelicOddUnitary E n) : ℂ := ∏ x, ∫ a : RealUnipotentSubgroup n,
  starRingEnd ℂ ((σ0.re x).co (t.u x) (t.u' x) (a.1 * archimedeanProjection x g)) * (ψ.re x a.1)⁻¹ ∂haarAny _
def IsArchimedeanBruhatFunction (β : ArchimedeanUnitarySubgroup E n → NNReal) : Prop := Continuous β ∧
  ∀ x, ∫⁻ a : (OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (ArchimedeanUnitarySubgroup E n), β (a.1 * x) ∂haarAny _ = 1
variable (σ0)
def RealPlaceWhittakerVectorBound (κ' : ℝ) : Prop := (∃ t : ArchimedeanTestVectors σ0, t.w ≠ 0) ∧ ∀ t : ArchimedeanTestVectors σ0, UnitaryConverseTheorem.SemilocalFunctionConditions ψ ∅ κ' t.w ∧
  (∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g) ∧
  (∀ β, IsArchimedeanBruhatFunction β → ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _ < ⊤) ∧
  (∀ J : Subgroup (FiniteAdelicSubgroup E n), IsOpen (J : Set (FiniteAdelicSubgroup E n)) → ∃ α ∈ UnitaryTestFunctions _, ∀ F : AdelicOddUnitary E n → ℂ, Continuous F →
    (∀ g, ∀ y ∈ ArchimedeanUnitarySubgroup E n, F (g * y) = F g) → (∀ g, ∀ j ∈ J, F (g * j.1) = F g) → LocalHarmonicAnalysis.CuspFormDecay.cv m.μ α (t.w * F) = t.w * F) ∧
  ∀ σ φ β, IsCusp m σ → SmV m σ φ → IsArchimedeanBruhatFunction β → ∀ h0 ∈ FiniteAdelicSubgroup E n,
    ∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (Wφ ψ m φ (y.1 * h0) * t.w y.1) ∂haarAny _ ≠ 0 → ∀ x, Contains m σ (σ0.re x) (archimedeanInclusion₂ x)
structure IsLocalFunctionFamily (ψ : UnramifiedTraceCharacter E) (wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ) : Prop where
  cont : ∀ v g, Continuous fun τ => wv τ v g
  lev : ∀ v, IsOpen {k : LocalOddUnitary n v | ∀ τ, rt k (wv τ v) = wv τ v}
  eqv : ∀ τ v, ∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, wv τ v (x * g) = semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument x) * wv τ v g
  sph : ∀ᶠ v in cofinite, ∀ τ, UnitaryLift.IsNormalizedSphericalOddUnitary (wv τ v)
  bd : ∃ B : V E → ℝ, (∀ v, 1 ≤ B v) ∧ (Summable fun v => B v - 1) ∧
    ∀ τ v, doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (wv τ v) ≤ ENNReal.ofReal (B v)
  cusp : ∃ (v : V E) (m0 : LocalOddUnitary n v → ℂ), IsLocallyConstant m0 ∧ HasCompactSupport m0 ∧
    (∀ τ g, ∫ x, m0 x * wv τ v (g * x) ∂haarAny _ = wv τ v g) ∧ ∀ j, 1 ≤ j → j ≤ n →
      ∀ ν : Measure (UQ n j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m0 (x * u.1 * y) ∂ν = 0
variable {σ0} in
def ArchimedeanTestVectors.wI (t : ArchimedeanTestVectors σ0) (wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ) (h : ℝ → ℂ) (g : AdelicOddUnitary E n) : ℂ :=
  t.w g * ∫ τ, h τ * ∏ᶠ v, wv τ v (pV v g)
def UnfoldingIdentity : Prop := ∀ β, IsArchimedeanBruhatFunction β → ∃ c : ℝ, 0 < c ∧ ∀ (t : ArchimedeanTestVectors σ0) wv (h : ℝ → ℂ) Rp, IsLocalFunctionFamily ψ wv → Integrable h → UnitaryConverseTheorem.IsUnipotentCosetTransversal Rp →
  (∀ g, (Integrable fun τ => h τ * ∏ᶠ v, wv τ v (pV v g)) ∧ Summable fun γ : Rp => t.wI wv h (rationalPointsToAdelic₂ γ.1 * g)) ∧
  (fun g => ∑' γ : Rp, t.wI wv h (rationalPointsToAdelic₂ γ.1 * g)) ∈ C2 (ΓG E n) (𝒩G E n) m.μ m.D ∧
  ∀ σ φ, IsCusp m σ → SmV m σ φ →
    (Wφ ψ m φ = 0 → ∫ g in m.D, (∑' γ : Rp, t.wI wv h (rationalPointsToAdelic₂ γ.1 * g)) * φ g ∂m.μ = 0) ∧
    ∀ (WR : AdelicOddUnitary E n → ℂ) (W : ∀ v : V E, LocalOddUnitary n v → ℂ), (∀ v, FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C) →
      (∀ᶠ v in cofinite, UnitaryLift.IsNormalizedSphericalOddUnitary (W v)) →
      (∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Wφ ψ m φ (g * x) = WR g * ∏ᶠ v, W v (pV v x)) → Wφ ψ m φ ≠ 0 →
      (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (wv τ v)) ∧ (Integrable fun τ => h τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (wv τ v)) ∧
      ∫ g in m.D, (∑' γ : Rp, t.wI wv h (rationalPointsToAdelic₂ γ.1 * g)) * φ g ∂m.μ =
        c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (WR y.1 * t.w y.1) ∂haarAny _) * ∫ τ, h τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (wv τ v)
def Glob (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) : Prop := PlaceDecomposition ψ n ∧ SiegelHeightProperties E n ∧ StEis E n ∧ SmoothedVectorProperties ψ m ∧ UnitaryFlathTheorem ψ m ∧ CommonArchimedeanWhittaker ψ m ∧
  StGSec ψ n ∧ EulerG E n ∧ EulerH E n ∧ StExFD E n ∧ StConvR ψ m ∧ ArchimedeanZetaNonvanishing ψ m ∧ StEnt m ∧ UnfoldingToUnipotent ψ m
def ForallUnitaryZetaData (Q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E),
    BorelRadicalQuotientMeasure E n → Sigma0 ψ n κ → LT E n → Prop) : Prop := Base → Loc → RankinSelbergTheory.JacquetShalikaBound₂ →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ)
    (ℒ : LT E n), Unr E → 1 ≤ n → Glob ψ m → Lift m σ0 ℒ → Q E n κ ψ m σ0 ℒ
def PlaceByPlaceStatementAll : Prop := ForallUnitaryZetaData fun _ _ _ _ _ _ _ m σ0 ℒ => DualZetaIntegralTwoExpressions m σ0 ℒ
def GammaRatioProductOneAll : Prop := ForallUnitaryZetaData fun _ _ _ _ _ _ _ m σ0 ℒ => DualZetaIntegralTwoExpressions m σ0 ℒ → GammaRatioProductOne m σ0 ℒ
def TEq : Prop := ForallUnitaryZetaData fun _ _ _ _ _ _ _ m σ0 ℒ => CuspidalDensityOnTori₂ → GammaRatioProductOne m σ0 ℒ → UnitaryLift.GammaFactorProportionality m σ0 ℒ
def WhittakerVectorBoundAll : Prop := ForallUnitaryZetaData fun _ _ _ _ n κ _ m σ0 _ => ∀ κ' : ℝ,
  n * |κ'| + 3 * (4 * (2 * n + 1) ^ 2 + 1) ≤ κ → RealPlaceWhittakerVectorBound m σ0 κ'
def UnfoldingIdentityOfBound : Prop := ForallUnitaryZetaData fun _ _ _ _ _ _ _ m σ0 _ => RealPlaceWhittakerVectorBound m σ0 0 → UnfoldingIdentity m σ0
def ZetaIntegralConclusionOfUnfolding : Prop := ForallUnitaryZetaData fun _ _ _ _ n _ _ m σ0 ℒ => ∀ κ' b0 ς : ℝ, 0 ≤ b0 → b0 + n + 2 ≤ ς → RealPlaceWhittakerVectorBound m σ0 κ' → UnfoldingIdentity m σ0 →
  ∀ (φ : UnitaryLift.Datum σ0.S n b0) g k, IsNiceWithTwistFactor m σ0 ℒ φ g k → ∀ pk : UnitaryLift.LocalPack m σ0 φ, UnitaryConverseTheorem.SectionSeriesIdentity pk ℒ g k κ' ς
def EndEq : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n)
  (σ0 : Sigma0 ψ n κ) (ℒ : LT E n), Unr E → 1 ≤ n → Lift m σ0 ℒ → UnitaryLift.GammaFactorProportionality m σ0 ℒ
def ExistsRealPlaceGenericComponent : Prop := ∀ (n : ℕ) (κ : ℝ), ∃ k0 : ℕ, ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (ψ : UnramifiedTraceCharacter E)
  (w : AutomorphicRepresentationsGL.CP E), ∀ k ≥ k0, ∀ a : ℤ, ∃ σ : URep (RealOddUnitary n), InfChar σ (fun i => (a : ℂ) + (k : ℂ) * (ixE n i : ℕ)) ∧
    Decay σ κ ∧ Gen σ (OddUnitaryBorelRadical n ℂ) (ψ.re w)
def EndGlob : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E), Unr E → 1 ≤ n →
  Nonempty (BorelRadicalQuotientMeasure E n) ∧ ∀ m : BorelRadicalQuotientMeasure E n, Glob ψ m
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
structure GlobalIngredients : Prop where
  base : Base
  h : SiegelHeightPropertiesAll
  adm : SiegelSectionAdmissibility
  basic : TBasic
  hecke : THecke
  bruhatStatement : TBruhat
  levi : SiegelLeviProperty
  eis : SiegelEisensteinAssembly
  pl : TPl
  auxiliary_fact₃ : AllSmoothedVectorProperties
  fl : AllFlathTheorem
  archimedeanWhittaker₂ : AllCommonArchimedeanWhittaker
  gs : GlobalSectionObligation
  eul : TEuler
  cv : TConvR
  nv : ArchimedeanZetaNonvanishingAll
  entireAndUnfolding : AllEntireAndUnfolding
theorem endGlob_of (T : GlobalIngredients) (hw : TWh) (hs : TSphOne) : EndGlob := fun E _ _ _ n ψ hu hn => by
  have pl := T.pl T.base E n ψ hu
  refine ⟨pl.2.2.2.2.2.2.2.2.2.2.2.2, fun m => ?_⟩
  have lw : LocalWhittakerUniqueness₂ ψ n := ⟨fun v => hw E n v _ hn (pl.2.2.2.2.2.2.1 v),
    pl.2.2.2.2.2.2.2.1.mono fun v h => (hs E n v _ hn (pl.2.2.2.2.2.2.1 v) h).1⟩
  have h := T.h T.base E n hu hn
  have sm := T.auxiliary_fact₃ T.base E n ψ m hu hn pl
  have gs := T.gs T.base E n ψ m hu hn pl h
  have eu := T.eul T.base E n ψ m hu hn pl
  have cv := T.cv T.base E n ψ m hu hn pl sm h eu.2.2
  have un := T.entireAndUnfolding T.base E n ψ m hu hn pl sm h
  exact ⟨pl, h, T.eis T.h T.adm T.basic T.hecke T.bruhatStatement T.levi T.base E n hu hn, sm, T.fl T.base E n ψ m hu hn pl sm lw,
    T.archimedeanWhittaker₂ T.base E n ψ m hu hn pl sm lw, gs, eu.1, eu.2.1, eu.2.2, cv, T.nv T.base E n ψ m hu hn pl sm h eu.2.2 gs cv, un.1, un.2⟩
theorem endEq_of (B : Base) (G : EndGlob) (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) (a : PlaceByPlaceStatementAll) (b : GammaRatioProductOneAll) (c : TEq) (d : CuspidalDensityOnTori₂) : EndEq :=
  fun E _ _ _ n κ ψ m σ0 ℒ hu hn hL =>
    have g := (G E n ψ hu hn).2 m
    c B l js E n κ ψ m σ0 ℒ hu hn g hL d (b B l js E n κ ψ m σ0 ℒ hu hn g hL (a B l js E n κ ψ m σ0 ℒ hu hn g hL))
theorem zeta_integral_main_theorem_of_base (B : Base) (G : EndGlob) (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) (a : WhittakerVectorBoundAll) (b : UnfoldingIdentityOfBound) (c : ZetaIntegralConclusionOfUnfolding) : UnitaryConverseTheorem.UnitarySeriesHypotheses := by
  intro n d n0 b0 hn hb
  refine ⟨b0 + n + 2, fun ς hς κ' => ⟨n * |κ'| + 3 * (4 * (2 * n + 1) ^ 2 + 1), ?_⟩⟩
  intro κ hκ E _ _ _ hu _ ψ m σ0 ℒ _ hL
  have g := (G E n ψ hu hn).2 m
  have h0 := a B l js E n κ ψ m σ0 ℒ hu hn g hL 0 (by
    have : 0 ≤ (n : ℝ) * |κ'| := by positivity
    simp only [abs_zero, mul_zero, zero_add]; linarith)
  exact c B l js E n κ ψ m σ0 ℒ hu hn g hL κ' b0 ς hb hς (a B l js E n κ ψ m σ0 ℒ hu hn g hL κ' hκ)
    (b B l js E n κ ψ m σ0 ℒ hu hn g hL h0)
theorem real_place_generic_component_of_hypotheses (h : ExistsGenericUnitaryRepLargeStepTwoConst) (hre : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E) w,
    ∃ c : ℝ, c ≠ 0 ∧ ∀ g : RealOddUnitary n, ψ.re w g =
      Complex.exp (2 * Real.pi * Complex.I * (c * (UnitaryLift.whittakerArgument (A := ℂ) g).re : ℝ))) : ExistsRealPlaceGenericComponent := fun n κ => by
  obtain ⟨k0, h⟩ := h n κ
  refine ⟨k0, fun E _ _ _ ψ w k hk a => ?_⟩
  obtain ⟨c, c0, hc⟩ := hre E n ψ w
  obtain ⟨σ, h1, h2, h3⟩ := h k hk a c c (by exact_mod_cast c0) (by exact_mod_cast c0) (ixE n)
  refine ⟨σ, h1, h2, ?_⟩
  have : ψ.re w = unitaryGenericCharacter n c c := funext fun g => by
    rw [hc]; unfold unitaryGenericCharacter; rw [← mul_add, Complex.re_ofReal_mul]; rfl
  rw [this]; exact h3
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
namespace UnramifiedFixedVectorUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
def SphOff (ψ : UnramifiedTraceCharacter E) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) (S : Finset (V E)) (fA : LocalSectionFamily₃ E n) : Prop :=
  ∀ v ∉ S, IsSec (UV ψ π du v) 0 (fA v) ∧ IsNormalizedSphericalFunction (fA v 1) ∧ (∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, fA v k = fA v 1) ∧
    ∀ g : LocalEvenUnitary n v → FnL n v, IsSec (UV ψ π du v) 0 g → (∀ x, ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, g (x * k) = g x) → g = g 1 1 • fA v
def PureSectionUnfoldingIdentity (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) : Prop :=
  ∀ π : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 → ∀ (p : UnitaryLift.CuspLocalWhittakerData ψ π) (S : Finset (V E)) (du : Bool),
  (∀ v ∉ S, UnitaryLift.Odd (ψ.at v) ∧ IsUnramifiedFamily (p.F v) ∧ ∀ w : Ov v, (π.loc w.1).Sph) →
  ∀ (μ : Measure (AdelicUnitaryNN E n)) (D : Set (AdelicUnitaryNN E n)), μ.IsHaarMeasure → IsSubgroupFundamentalDomain (ΓH E n) D μ →
  ∃ (fA : LocalSectionFamily₃ E n) (sy : ℂ → ℂ) (X : ℝ), SphOff ψ π du S fA ∧ (∀ s : ℂ, X < s.re → sy s ≠ 0) ∧
  ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → Off ℒ p σ S 𝒲 →
  ∀ (WR : AdelicOddUnitary E n → ℂ) (W : ∀ v : V E, LocalOddUnitary n v → ℂ) (φ : AdelicOddUnitary E n → ℂ), ArchimedeanWhittakerOccurs ψ m σ WR → SmV m σ φ →
    (∀ v, W v ∈ 𝒲 v) → (∀ v ∉ S, IsNormalizedSphericalOddUnitary (W v)) →
    (∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ h ∈ FiniteAdelicSubgroup E n, Wφ ψ m φ (g * h) = WR g * ∏ᶠ v, W v (pV v h)) →
  ∀ (FR : AdelicUnitaryNN E n → ℂ) (fv : LocalSectionFamily₃ E n) (f : AdelicUnitaryNN E n → ℂ), ArchimedeanSectionOccurs ψ π du FR → LocSec ψ π du fv →
    (∀ v ∉ S, fv v = fA v) → Sec π du f → IsPureTensorSection ψ f FR fv →
  ∀ s : ℂ, X < s.re → pairII μ D φ (eis (fl s f)) =
    ArchimedeanZetaIntegral₂ WR FR s * sy s * (if du then LSd ℒ p σ S s else PartialLFunctionProduct ℒ p σ S s) * ∏ v ∈ S, EvenUnitaryZetaIntegral (W v) (localHeightTwist s (fv v))
def PureSectionUnfoldingIdentityAll : Prop := ForallUnitaryZetaData fun _ _ _ _ _ _ _ m σ0 ℒ => PureSectionUnfoldingIdentity m σ0 ℒ
end UnramifiedFixedVectorUnique
end UnitaryWhittaker
end
end
section
open NumberField Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open Classical in
theorem V_eq (v : V E) {x : Pl E} (hx : x ∈ v.1) : v.1 = {x, cP x} := by
  classical
  obtain ⟨w, hw⟩ := v.2
  rw [hw] at hx ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rfl
  · show _ = {AutomorphyLiftingStatement.conjPlace E w, AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E w)}
    rw [AutomorphyLiftingStatement.cPl_cPl]; exact Finset.pair_comm _ _
theorem chosenPlaceAbove_val_injective : Function.Injective fun v : V E => (chosenPlaceAbove₂ v).1 := by
  intro v v' h
  simp only at h
  exact Subtype.ext (by rw [V_eq v (chosenPlaceAbove₂ v).2, V_eq v' (chosenPlaceAbove₂ v').2, h])
theorem card_Ov_le_two (v : V E) : Fintype.card (Ov v) ≤ 2 := by
  classical
  rw [Fintype.card_coe]
  rw [V_eq v (chosenPlaceAbove₂ v).2]
  exact Finset.card_le_two
theorem one_lt_placeResidueCard (v : V E) : 1 < residueCardAbove v := one_lt_residueCard₇ _
theorem placeResidueCard_pos (v : V E) : 0 < residueCardAbove v := residueCard_pos₃ _
theorem summable_qE_rpow_neg_two : Summable fun v : V E => residueCardAbove v ^ (-2 : ℝ) :=
  (summable_residueCard_rpow_neg₂ (F := E) one_lt_two).comp_injective chosenPlaceAbove_val_injective
theorem eulerProduct_ne_zero_and_tprod_inv {T : Finset (V E)} {a : V E → ℂ} {K : ℝ} (h : ∀ v ∉ T, a v ≠ 0 ∧ ‖a v - 1‖ ≤ K * residueCardAbove v ^ (-2 : ℝ)) :
    Multipliable (fun v : {v // v ∉ T} => a v) ∧ ∏' v : {v // v ∉ T}, a v ≠ 0 ∧
    Multipliable (fun v : {v // v ∉ T} => (a v)⁻¹) ∧ ∏' v : {v // v ∉ T}, (a v)⁻¹ = (∏' v : {v // v ∉ T}, a v)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := AbstractUnfolding.hasProd_inv (a := fun v : {v // v ∉ T} => a v)
    (((summable_qE_rpow_neg_two (E := E)).mul_left K).subtype _) (fun v => (h v v.2).2) fun v => (h v v.2).1
  exact ⟨h1, h2, h3.multipliable, h3.tprod_eq⟩
theorem prod_near {ι : Type} (s : Finset ι) (u : ι → ℂ) : ‖∏ i ∈ s, (1 + u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hP : ‖∏ i ∈ s, (1 + u i)‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) := by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_add_le_of_le (by simp) le_rfl
    calc ‖(1 + u a) * ∏ i ∈ s, (1 + u i) - 1‖ = ‖(∏ i ∈ s, (1 + u i) - 1) + u a * ∏ i ∈ s, (1 + u i)‖ := by ring_nf
      _ ≤ (∏ i ∈ s, (1 + ‖u i‖) - 1) + ‖u a‖ * ∏ i ∈ s, (1 + ‖u i‖) := by
        refine (norm_add_le _ _).trans (add_le_add ih ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = _ := by ring
theorem pow_near (N : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : (1 + ε) ^ N - 1 ≤ (2 ^ N - 1) * ε := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : (1 + ε) * ((1 + ε) ^ N - 1) ≤ 2 * ((2 ^ N - 1) * ε) :=
      mul_le_mul (by linarith) ih (by nlinarith [one_le_pow₀ (show 1 ≤ 1 + ε by linarith) (n := N)]) (by norm_num)
    rw [pow_succ, pow_succ]; nlinarith
theorem prod_near' {ι : Type} (s : Finset ι) (u : ι → ℂ) {ε : ℝ} (h : ∀ i ∈ s, ‖u i‖ ≤ ε) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 2) : ∏ i ∈ s, (1 + u i) ≠ 0 ∧ ‖∏ i ∈ s, (1 + u i) - 1‖ ≤ 2 ^ s.card * ε := by
  refine ⟨Finset.prod_ne_zero_iff.2 fun i hi e => ?_, ?_⟩
  · have : u i = -1 := by linear_combination e
    have := h i hi; rw [‹u i = -1›] at this; simp at this; linarith
  · refine (prod_near s u).trans ?_
    have : ∏ i ∈ s, (1 + ‖u i‖) ≤ (1 + ε) ^ s.card := by
      rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => by linarith [h i hi]
    have := pow_near s.card h0 (by linarith)
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) s.card]
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
