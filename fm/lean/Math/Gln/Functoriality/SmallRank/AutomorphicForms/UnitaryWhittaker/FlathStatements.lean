import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ}
def SmV (m : BorelRadicalQuotientMeasure E n) (σ : Rep E n) (φ : AdelicOddUnitary E n → ℂ) : Prop := φ ∈ σ ∧ φ ∈ Submodule.span ℂ {φ | ∃ α ∈ UnitaryTestFunctions _, ∃ v : AdelicOddUnitary E n → ℂ,
  Measurable v ∧ (∀ γ ∈ ΓG E n, ∀ g, v (γ * g) = v g) ∧
  (∀ ε : ENNReal, 0 < ε → ∃ φ' ∈ σ, eLpNorm (v - φ') 2 (m.μ.restrict m.D) < ε) ∧ φ = LocalHarmonicAnalysis.CuspFormDecay.cv m.μ α v}
variable (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n)
def ArchimedeanWhittakerOccurs (σ : Rep E n) (WR : AdelicOddUnitary E n → ℂ) : Prop :=
  ∃ φ, SmV m σ φ ∧ ∃ h0 ∈ FiniteAdelicSubgroup E n, ∀ g ∈ ArchimedeanUnitarySubgroup E n, WR g = Wφ ψ m φ (g * h0)
def LocalWhittakerUniqueness₂ (ψ : UnramifiedTraceCharacter E) (n : ℕ) : Prop :=
  (∀ v, LocalHarmonicAnalysis.LocalWhittakerUniqueness (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) fun x => (semilocalAddChar₂ (ψ.at v) (whittakerArgument x))⁻¹) ∧
  ∀ᶠ v in cofinite, LocalHarmonicAnalysis.SphOne (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) (fun x => (semilocalAddChar₂ (ψ.at v) (whittakerArgument x))⁻¹) (OddUnitaryIntegralPoints n v)
def PlaceDecomposition (ψ : UnramifiedTraceCharacter E) (n : ℕ) : Prop :=
  (∀ (v : V E) (g : LocalOddUnitary n v), pV v (finitePlaceInclusion v g) = g ∧ (∀ v' ≠ v, pV v' (finitePlaceInclusion v g) = 1) ∧ ∀ w, archimedeanProjection w (finitePlaceInclusion v g) = 1) ∧
  (∀ (w : AutomorphicRepresentationsGL.CP E) (g : RealOddUnitary n), archimedeanProjection w (archimedeanInclusion₂ w g) = g ∧ (∀ w' ≠ w, archimedeanProjection w' (archimedeanInclusion₂ w g) = 1) ∧ ∀ v : V E, pV v (archimedeanInclusion₂ w g) = 1) ∧
  (∀ g g' : AdelicOddUnitary E n, (∀ w, archimedeanProjection w g = archimedeanProjection w g') → (∀ v, pV v g = pV v g') → g = g') ∧
  (∃ e : (AutomorphicRepresentationsGL.CP E → RealOddUnitary n) ≃ₜ* ArchimedeanUnitarySubgroup E n, ∀ x w, archimedeanProjection w (e x).1 = x w) ∧
  (∃ e : ArchimedeanUnitarySubgroup E n × FiniteAdelicSubgroup E n ≃ₜ* AdelicOddUnitary E n, ∀ x, e x = x.1.1 * x.2.1) ∧
  (∃ R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n), (∀ v h, R.ev v h = pV v h.1) ∧ ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) ∧
  (∀ v, IsUnramifiedAdditiveDatum (ψ.at v)) ∧ (∀ᶠ v in cofinite, Odd (ψ.at v)) ∧
  (∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ψ.χ (whittakerArgument u) = (∏ w, ψ.re w (archimedeanProjection w u)) * ∏ᶠ v, semilocalAddChar₂ (ψ.at v) (whittakerArgument (pV v u))) ∧
  (∀ w, ∃ c : ℝ, c ≠ 0 ∧ ∀ g : RealOddUnitary n, ψ.re w g = Complex.exp (2 * Real.pi * Complex.I * (c * (whittakerArgument (A := ℂ) g).re : ℝ))) ∧
  ΓG E n = ΓU _ ∧ 𝒩G E n = (unitaryDatumG E n).𝒩 ∧ Nonempty (BorelRadicalQuotientMeasure E n)
def SmoothedVectorProperties : Prop := ∀ σ, IsCusp m σ →
  (∀ φ φ' (c : ℂ) g, SmV m σ φ → SmV m σ φ' → SmV m σ (φ + φ') ∧ SmV m σ (c • φ) ∧ SmV m σ (rt g φ) ∧ IsFiniteSmooth φ ∧
    (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧ ∀ Ω c (M : ℝ), (unitaryDatumG E n).IsΩ Ω → ∃ C, ∀ g t, (unitaryDatumG E n).Sieg Ω c g t → ‖φ g‖ ≤ C * Real.exp (-M * ‖t‖)) ∧
  (∀ φ ∈ σ, ∀ α ∈ UnitaryTestFunctions _, SmV m σ (LocalHarmonicAnalysis.CuspFormDecay.cv m.μ α φ)) ∧
  (∀ φ ∈ σ, ∀ Ω, IsCompact Ω → ∀ ε : ℝ, 0 < ε → ∃ φ', SmV m σ φ' ∧
    eLpNorm (φ - φ') 2 (m.μ.restrict m.D) < ENNReal.ofReal ε ∧ ∀ g ∈ Ω, ‖φ g - φ' g‖ < ε) ∧
  (Generic ψ m σ → ∃ WR, ArchimedeanWhittakerOccurs ψ m σ WR ∧ WR 1 ≠ 0)
def UnitaryFlathTheorem : Prop := ∀ σ, IsCusp m σ → Generic ψ m σ → (∃ 𝒲, IsComp ψ m σ 𝒲) ∧ ∀ 𝒲, IsComp ψ m σ 𝒲 →
  (∀ WR W, ArchimedeanWhittakerOccurs ψ m σ WR → IsPureTensorOddUnitary 𝒲 W → ∃ φ, SmV m σ φ ∧
    ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ h ∈ FiniteAdelicSubgroup E n, Wφ ψ m φ (g * h) = WR g * ∏ᶠ v, W v (pV v h)) ∧
  (∀ φ, SmV m σ φ → ∃ (k : ℕ) (f : Fin k → AdelicOddUnitary E n → ℂ), φ = ∑ j, f j ∧ ∀ j, SmV m σ (f j) ∧ ∃ WR W, ArchimedeanWhittakerOccurs ψ m σ WR ∧
    IsPureTensorOddUnitary 𝒲 W ∧ ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ h ∈ FiniteAdelicSubgroup E n, Wφ ψ m (f j) (g * h) = WR g * ∏ᶠ v, W v (pV v h)) ∧
  (∀ W, IsPureTensorOddUnitary 𝒲 W → (∀ v, ∃ C, ∀ g, ‖W v g‖ ≤ C) ∧ ∃ C, ∀ h : AdelicOddUnitary E n, ‖∏ᶠ v, W v (pV v h)‖ ≤ C) ∧
  ∀ 𝒲', IsComp ψ m σ 𝒲' → 𝒲' = 𝒲
def CommonArchimedeanWhittaker : Prop := ∀ (σ0 : AutomorphicRepresentationsGL.CP E → URep (RealOddUnitary n)) σ σ', IsCusp m σ → IsCusp m σ' → Generic ψ m σ → Generic ψ m σ' →
  (∀ w, Contains m σ (σ0 w) (archimedeanInclusion₂ w)) → (∀ w, Contains m σ' (σ0 w) (archimedeanInclusion₂ w)) → ∀ WR, ArchimedeanWhittakerOccurs ψ m σ' WR → ArchimedeanWhittakerOccurs ψ m σ WR
def FinitePartUnitaryNN (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (AdelicUnitaryNN E n) := (FiniteAdelicSubgroup E n).comap emb
def ArchimedeanPartUnitaryNN (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (AdelicUnitaryNN E n) := (ArchimedeanUnitarySubgroup E n).comap emb
def SectionWhittakerValue₂ (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : ℂ := RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 (fun a => f (mA a * x)) 1
def UV (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) (v : V E) : Submodule ℂ (FnL n v) :=
  (if du then dualWhittakerSpace else id) (PlaceTensorSpan fun w => Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1)))
def ArchimedeanSectionOccurs (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) (FR : AdelicUnitaryNN E n → ℂ) : Prop :=
  ∃ f, Sec π du f ∧ ∃ x0 ∈ FinitePartUnitaryNN E n, ∀ y ∈ ArchimedeanPartUnitaryNN E n, FR y = SectionWhittakerValue₂ ψ f (y * x0)
abbrev LocalSectionFamily₃ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := ∀ v : V E, LocalEvenUnitary n v → FnL n v
def IsNormalizedSphericalFunction {v : V E} (W : FnL n v) : Prop := W 1 = 1 ∧ ∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W
def LocSec (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) (fv : LocalSectionFamily₃ E n) : Prop := (∀ v, IsSec (UV ψ π du v) 0 (fv v)) ∧
  ∀ᶠ v in cofinite, IsNormalizedSphericalFunction (fv v 1) ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, fv v k = fv v 1
def IsPureTensorSection (f FR : AdelicUnitaryNN E n → ℂ) (fv : LocalSectionFamily₃ E n) : Prop :=
  ∀ y ∈ ArchimedeanPartUnitaryNN E n, ∀ x ∈ FinitePartUnitaryNN E n, SectionWhittakerValue₂ ψ f (y * x) = FR y * ∏ᶠ v, fv v (evenFinitePlaceProjection v x) 1
def hv {v : V E} (g : LocalEvenUnitary n v) : ℝ := Classical.epsilon fun r => ∃ a b, ∃ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, g = UnitaryLift.mH a * UnitaryLift.nH b * k ∧ r = abA a
def localHeightTwist {v : V E} (s : ℂ) (f : LocalEvenUnitary n v → FnL n v) (x : LocalEvenUnitary n v) : FnL n v := (hv x : ℂ) ^ s • f x
def StGSec (ψ : UnramifiedTraceCharacter E) (n : ℕ) : Prop :=
  (∀ (v : V E) (a : LocalSiegelLevi n v) b g, hv (UnitaryLift.mH a * UnitaryLift.nH b * g) = abA a * hv g ∧ 0 < hv g ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, hv (g * k) = hv g ∧ hv k = 1) ∧
  (∀ y ∈ ArchimedeanPartUnitaryNN E n, ∀ x ∈ FinitePartUnitaryNN E n, hH (y * x) = hH y * ∏ᶠ v, hv (evenFinitePlaceProjection v x)) ∧
  ∀ π : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 → ∀ du, (∀ w, (π.loc w).Good ∧ Admis (π.loc w).π ∧ AutomorphicRepresentationsGL.Generic (π.loc w) (ψ.loc w)) ∧
  (∀ᶠ w in cofinite, (π.loc w).Sph) ∧
  (∀ FR fv, ArchimedeanSectionOccurs ψ π du FR → LocSec ψ π du fv → ∃ f, Sec π du f ∧ IsPureTensorSection ψ f FR fv) ∧
  (∀ f, Sec π du f → (SectionWhittakerValue₂ ψ f = 0 → f = 0) ∧ ∃ (k : ℕ) (g : Fin k → AdelicUnitaryNN E n → ℂ), f = ∑ j, g j ∧ ∀ j, Sec π du (g j) ∧
    ∃ FR fv, ArchimedeanSectionOccurs ψ π du FR ∧ LocSec ψ π du fv ∧ IsPureTensorSection ψ (g j) FR fv)
def ForallCMCharacterAndMeasure (Q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), UnramifiedTraceCharacter E → BorelRadicalQuotientMeasure E n → Prop) : Prop :=
  Base → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n), Unr E → 1 ≤ n → Q E n ψ m
def TPl : Prop := Base → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E), Unr E → PlaceDecomposition ψ n
def AllSmoothedVectorProperties : Prop := ForallCMCharacterAndMeasure fun _ _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m
def AllFlathTheorem : Prop := ForallCMCharacterAndMeasure fun _ _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m → LocalWhittakerUniqueness₂ ψ n → UnitaryFlathTheorem ψ m
def AllCommonArchimedeanWhittaker : Prop := ForallCMCharacterAndMeasure fun _ _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m → LocalWhittakerUniqueness₂ ψ n → CommonArchimedeanWhittaker ψ m
def GlobalSectionObligation : Prop := ForallCMCharacterAndMeasure fun E _ _ _ n ψ _ => PlaceDecomposition ψ n → SiegelHeightProperties E n → StGSec ψ n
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
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n)
def ArchimedeanUnipotentNN (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (ArchimedeanPartUnitaryNN E n) := (EvenUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf _
def βI (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : ArchimedeanPartUnitaryNN E n → NNReal := Classical.epsilon fun β =>
  Continuous β ∧ ∀ x, ∫⁻ a : ArchimedeanUnipotentNN E n, β (a.1 * x) ∂haarAny _ = 1
def zI (WR : AdelicOddUnitary E n → ℂ) (FR : AdelicUnitaryNN E n → ℂ) (s : ℂ) (y : ArchimedeanPartUnitaryNN E n) : ℂ :=
  (βI E n y : ℝ) * WR (emb y.1) * ((hH y.1 : ℂ) ^ s * FR y.1)
def ArchimedeanZetaIntegral₂ (WR : AdelicOddUnitary E n → ℂ) (FR : AdelicUnitaryNN E n → ℂ) (s : ℂ) : ℂ := ∫ y, zI WR FR s y ∂haarAny (ArchimedeanPartUnitaryNN E n)
def StConvR : Prop := ∃ X : ℝ, ∀ σ (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) du WR FR, IsCusp m σ → AutomorphicRepresentationsGL.Cen π.1 0 → ArchimedeanWhittakerOccurs ψ m σ WR →
  ArchimedeanSectionOccurs ψ π du FR → (∀ s : ℂ, X < s.re → Integrable (zI WR FR s) (haarAny _)) ∧ DifferentiableOn ℂ (ArchimedeanZetaIntegral₂ WR FR) {s | X < s.re}
def ArchimedeanZetaNonvanishing : Prop := ∀ σ (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) du, IsCusp m σ → Generic ψ m σ → AutomorphicRepresentationsGL.Cen π.1 0 → ∀ X : ℝ,
  ∃ WR FR, ∃ s : ℂ, ArchimedeanWhittakerOccurs ψ m σ WR ∧ ArchimedeanSectionOccurs ψ π du FR ∧ X < s.re ∧ ArchimedeanZetaIntegral₂ WR FR s ≠ 0
def pairII (μ : Measure (AdelicUnitaryNN E n)) (D : Set (AdelicUnitaryNN E n)) (φ : AdelicOddUnitary E n → ℂ) (𝓔 : AdelicUnitaryNN E n → ℂ) : ℂ :=
  ∫ h in D, φ (emb h) * 𝓔 h ∂μ
def StEnt : Prop := ∀ (μ : Measure (AdelicUnitaryNN E n)) D, μ.IsHaarMeasure → IsSubgroupFundamentalDomain (ΓH E n) D μ → ∀ σ φ, IsCusp m σ → SmV m σ φ →
  (∀ 𝓔 (B r : ℝ), Aut 𝓔 → (∀ x, ‖𝓔 x‖ ≤ B * ht x.1 ^ r) → IntegrableOn (fun h => φ (emb h) * 𝓔 h) D μ) ∧
  ∀ Et : ℂ → AdelicUnitaryNN E n → ℂ, (∀ x, Differentiable ℂ fun s => Et s x) → (∀ s, Aut (Et s)) →
    (∀ s₀, ∃ B r : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ x, ‖Et s x‖ ≤ B * ht x.1 ^ r) → Differentiable ℂ fun s => pairII μ D φ (Et s)
def UnfoldingToUnipotent : Prop := ∀ (μ : Measure (AdelicUnitaryNN E n)) D DN, μ.IsHaarMeasure → IsSubgroupFundamentalDomain (ΓH E n) D μ → IsSubgroupFundamentalDomain (ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E)) DN μ →
  ∃ X : ℝ, ∀ σ φ (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) du f, IsCusp m σ → SmV m σ φ → AutomorphicRepresentationsGL.Cen π.1 0 → Sec π du f → ∀ s : ℂ, X < s.re →
    (Aut (eis (fl s f)) ∧ ∃ B r : ℝ, ∀ x, ‖eis (fl s f) x‖ ≤ B * ht x.1 ^ r) ∧
    IntegrableOn (fun h => Wφ ψ m φ (emb h) * ((hH h : ℂ) ^ s * SectionWhittakerValue₂ ψ f h)) DN μ ∧
    pairII μ D φ (eis (fl s f)) = ∫ h in DN, Wφ ψ m φ (emb h) * ((hH h : ℂ) ^ s * SectionWhittakerValue₂ ψ f h) ∂μ
def EulerG (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop := ∀ (μ : Measure (AdelicOddUnitary E n)) DN
  (β : ArchimedeanUnitarySubgroup E n → NNReal), μ.IsHaarMeasure → IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ → Continuous β →
  (∀ x, ∫⁻ a : (OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (ArchimedeanUnitarySubgroup E n), β (a.1 * x) ∂haarAny _ = 1) → ∃ c : ℝ, 0 < c ∧
  ∀ (Φ f : AdelicOddUnitary E n → ℂ) (F : ∀ v : V E, LocalOddUnitary n v → ℂ), Continuous (fun y : ArchimedeanUnitarySubgroup E n => f y.1) →
    (∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), u ∈ ArchimedeanUnitarySubgroup E n → ∀ y ∈ ArchimedeanUnitarySubgroup E n, f (u * y) = f y) → (∀ v, Continuous (F v)) →
    (∀ v, ∀ u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, F v (u * g) = F v g) → (∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (F v)) →
    (∀ y ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Φ (y * x) = f y * ∏ᶠ v, F v (pV v x)) →
    (IntegrableOn Φ DN μ → (∃ y ∈ ArchimedeanUnitarySubgroup E n, f y ≠ 0) → (∀ v, F v ≠ 0) →
      Integrable (fun y : ArchimedeanUnitarySubgroup E n => (β y : ℝ) * f y.1) (haarAny _) ∧ (∀ v, doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v) < ⊤) ∧
      ∃ a, HasProd (fun v => doubleCosetIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v)) a ∧
        ∫ g in DN, Φ g ∂μ = c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * f y.1 ∂haarAny _) * a) ∧
    ∀ B : V E → ℝ, (∀ v, doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v) ≤ ENNReal.ofReal (B v)) → (∀ v, 1 ≤ B v) → (Summable fun v => B v - 1) →
      ∫⁻ g in DN, ‖Φ g‖ₑ ∂μ ≤ ENNReal.ofReal c * (∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖f y.1‖ₑ ∂haarAny _) * ENNReal.ofReal (∏' v, B v)
def EulerH (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop := ∀ (μ : Measure (AdelicUnitaryNN E n)) DN,
  μ.IsHaarMeasure → IsSubgroupFundamentalDomain (ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E)) DN μ → ∃ c : ℝ, 0 < c ∧
  ∀ (Φ f : AdelicUnitaryNN E n → ℂ) (F : ∀ v : V E, LocalEvenUnitary n v → ℂ), Continuous (fun y : ArchimedeanPartUnitaryNN E n => f y.1) →
    (∀ u ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E), u ∈ ArchimedeanPartUnitaryNN E n → ∀ y ∈ ArchimedeanPartUnitaryNN E n, f (u * y) = f y) → (∀ v, Continuous (F v)) →
    (∀ v, ∀ u ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, F v (u * g) = F v g) → (∀ᶠ v in cofinite, F v 1 = 1 ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, rt k (F v) = F v) →
    (∀ y ∈ ArchimedeanPartUnitaryNN E n, ∀ x ∈ FinitePartUnitaryNN E n, Φ (y * x) = f y * ∏ᶠ v, F v (evenFinitePlaceProjection v x)) →
    IntegrableOn Φ DN μ → (∃ y ∈ ArchimedeanPartUnitaryNN E n, f y ≠ 0) → (∀ v, F v ≠ 0) →
      Integrable (fun y : ArchimedeanPartUnitaryNN E n => (βI E n y : ℝ) * f y.1) (haarAny _) ∧ (∀ v, doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (UnitaryLift.EvenUnitaryIntegralPoints n v) (F v) < ⊤) ∧
      ∃ a, HasProd (fun v => doubleCosetIntegral (EvenUnitaryBorelRadical n _) (UnitaryLift.EvenUnitaryIntegralPoints n v) (F v)) a ∧
        ∫ g in DN, Φ g ∂μ = c * (∫ y : ArchimedeanPartUnitaryNN E n, (βI E n y : ℝ) * f y.1 ∂haarAny _) * a
def StExFD (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop :=
  (∀ μ : Measure (AdelicOddUnitary E n), μ.IsHaarMeasure → ∃ DN, IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ) ∧
  (∀ μ : Measure (AdelicUnitaryNN E n), μ.IsHaarMeasure → ∃ DN, IsSubgroupFundamentalDomain (ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E)) DN μ) ∧
  (∃ β : ArchimedeanUnitarySubgroup E n → NNReal, Continuous β ∧ ∀ x, ∫⁻ a : (OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (ArchimedeanUnitarySubgroup E n), β (a.1 * x) ∂haarAny _ = 1) ∧
  Continuous (βI E n) ∧ ∀ x, ∫⁻ a : ArchimedeanUnipotentNN E n, βI E n (a.1 * x) ∂haarAny _ = 1
def TEuler : Prop := ForallCMCharacterAndMeasure fun E _ _ _ n ψ _ => PlaceDecomposition ψ n → EulerG E n ∧ EulerH E n ∧ StExFD E n
def TConvR : Prop := ForallCMCharacterAndMeasure fun E _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m → SiegelHeightProperties E n → StExFD E n → StConvR ψ m
def ArchimedeanZetaNonvanishingAll : Prop := ForallCMCharacterAndMeasure fun E _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m → SiegelHeightProperties E n → StExFD E n → StGSec ψ n →
  StConvR ψ m → ArchimedeanZetaNonvanishing ψ m
def AllEntireAndUnfolding : Prop := ForallCMCharacterAndMeasure fun E _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m → SiegelHeightProperties E n → StEnt m ∧ UnfoldingToUnipotent ψ m
end UnitaryWhittaker
end
end
section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H)
def ComponentKernel (v : I) : Subgroup H := (R.ev v).ker
theorem mem_componentKernel {v : I} {h : H} : h ∈ ComponentKernel R v ↔ R.ev v h = 1 := MonoidHom.mem_ker
theorem isClosed_Bk (v : I) : IsClosed (ComponentKernel R v : Set H) := by
  rw [ComponentKernel, MonoidHom.coe_ker]; exact isClosed_singleton.preimage (R.ev_cont v)
theorem ev_emb_mul_ne {v w : I} (hw : w ≠ v) (g : G v) (x : H) : R.ev w (R.emb v g * x) = R.ev w x := by
  rw [map_mul, R.ev_ne v w g hw, one_mul]
def componentKernelMulEquiv (v : I) : G v × ComponentKernel R v ≃* H where
  toFun p := R.emb v p.1 * p.2.1
  invFun h := (R.ev v h, ⟨(R.emb v (R.ev v h))⁻¹ * h, by
    rw [mem_componentKernel, map_mul, map_inv, R.ev_emb, inv_mul_cancel]⟩)
  left_inv p := by
    have h2 : R.ev v p.2.1 = 1 := p.2.2
    have e : R.ev v (R.emb v p.1 * p.2.1) = p.1 := by rw [map_mul, R.ev_emb, h2, mul_one]
    refine Prod.ext e (Subtype.ext ?_)
    show (R.emb v (R.ev v (R.emb v p.1 * p.2.1)))⁻¹ * (R.emb v p.1 * p.2.1) = p.2.1
    rw [e, inv_mul_cancel_left]
  right_inv h := by simp
  map_mul' p q := by
    refine R.ext _ _ fun w => ?_
    have hp : R.ev v p.2.1 = 1 := p.2.2
    have hq : R.ev v q.2.1 = 1 := q.2.2
    by_cases hw : w = v
    · subst hw; simp [map_mul, R.ev_emb, hp, hq]
    · simp [map_mul, R.ev_ne _ _ _ hw]
def dec (v : I) : G v × ComponentKernel R v ≃ₜ* H :=
  { componentKernelMulEquiv R v with
    continuous_toFun := ((R.emb_cont v).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
    continuous_invFun := (R.ev_cont v).prodMk (Continuous.subtype_mk
      (((R.emb_cont v).comp (R.ev_cont v)).inv.mul continuous_id) _) }
theorem dec_apply (v : I) (p : G v × ComponentKernel R v) : dec R v p = R.emb v p.1 * p.2.1 := rfl
theorem ev_dec (v : I) (p : G v × ComponentKernel R v) : R.ev v (dec R v p) = p.1 := by
  have h2 : R.ev v p.2.1 = 1 := p.2.2
  rw [dec_apply, map_mul, R.ev_emb, h2, mul_one]
theorem ev_dec_ne {v w : I} (hw : w ≠ v) (p : G v × ComponentKernel R v) : R.ev w (dec R v p) = R.ev w p.2.1 := by
  rw [dec_apply, ev_emb_mul_ne R hw]
def boxOutside (S : Finset I) : Set H := {h | ∀ v ∉ S, R.ev v h ∈ R.Kc v 0}
theorem isOpen_boxOutside (S : Finset I) : IsOpen (boxOutside R S) := by
  have h0 : IsOpen {h | ∀ v, R.ev v h ∈ R.Kc v ((fun _ => 0) v)} := R.box_open _ (.of_forall fun _ => rfl)
  refine isOpen_iff_forall_mem_open.2 fun h hh => ⟨{x | h⁻¹ * x ∈ {h | ∀ v, R.ev v h ∈ R.Kc v ((fun _ => 0) v)}},
    fun x hx v hv => ?_, h0.preimage (continuous_const_mul _), by simp [one_mem]⟩
  have := mul_mem (hh v hv) (hx v)
  rwa [← map_mul, mul_inv_cancel_left] at this
variable [DecidableEq I]
theorem dec_mem_boxOutside_iff {v : I} {S : Finset I} (hv : v ∉ S) (p : G v × ComponentKernel R v) :
    dec R v p ∈ boxOutside R S ↔ p.1 ∈ R.Kc v 0 ∧ p.2.1 ∈ boxOutside R (insert v S) := by
  constructor
  · intro h
    refine ⟨by simpa [ev_dec] using h v hv, fun w hw => ?_⟩
    have hw' : w ≠ v := fun e => hw (e ▸ Finset.mem_insert_self _ _)
    rw [← ev_dec_ne R hw' p]; exact h w fun m => hw (Finset.mem_insert_of_mem m)
  · rintro ⟨h1, h2⟩ w hw
    by_cases e : w = v
    · subst e; rwa [ev_dec]
    · rw [ev_dec_ne R e]; exact h2 w (by simp [e, hw])
theorem dec_mem_boxOutside_insert_iff {v : I} {S : Finset I} (p : G v × ComponentKernel R v) :
    dec R v p ∈ boxOutside R (insert v S) ↔ p.2.1 ∈ boxOutside R (insert v S) := by
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  have hw' : w ≠ v := fun e => hw (e ▸ Finset.mem_insert_self _ _)
  rw [ev_dec_ne R hw']
section meas
variable [∀ v, LocallyCompactSpace (G v)] [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)]
  [∀ v, BorelSpace (G v)] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H]
instance (v : I) : LocallyCompactSpace (ComponentKernel R v) := SymplecticTransfer.locallyCompactSpace_closed_subgroup (isClosed_Bk R v)
def decE (v : I) : (G v × ComponentKernel R v) ≃ᵐ H := (dec R v).toHomeomorph.toMeasurableEquiv
theorem coe_decE (v : I) : ⇑(decE R v) = ⇑(dec R v) := rfl
theorem exists_dec (v : I) (μ : Measure H) [μ.IsHaarMeasure] (α : Measure (G v)) [α.IsHaarMeasure] :
    ∃ β : Measure (ComponentKernel R v), SFinite β ∧ β.IsHaarMeasure ∧ μ = Measure.map (decE R v) (α.prod β) := by
  set β0 : Measure (ComponentKernel R v) := Measure.haar
  have hm := (dec R v).isHaarMeasure_map (α.prod β0)
  have e := Measure.isMulLeftInvariant_eq_smul (Measure.map (dec R v) (α.prod β0)) μ
  set s := Measure.haarScalarFactor (Measure.map (dec R v) (α.prod β0)) μ
  have hs : s ≠ 0 := by
    rintro h0
    rw [h0, zero_smul] at e
    exact (Measure.IsOpenPosMeasure.open_pos (μ := Measure.map (dec R v) (α.prod β0)) Set.univ isOpen_univ
      Set.univ_nonempty) (by rw [e]; rfl)
  refine ⟨((s : ℝ≥0∞)⁻¹) • β0, inferInstance, Measure.IsHaarMeasure.smul _ (by simp) (by simpa using hs), ?_⟩
  rw [coe_decE, Measure.prod_smul_right, Measure.map_smul, e, ENNReal.smul_def s μ, smul_smul,
    ENNReal.inv_mul_cancel (by simpa using hs) ENNReal.coe_ne_top, one_smul]
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
theorem key_indicator_prod_insert {a : I} {S : Finset I} (ha : a ∉ S) {X : Type} [CommMonoidWithZero X] (φ : ∀ v, G v → X)
    (p : G a × ComponentKernel R a) : (boxOutside R (insert a S)).indicator (fun h => ∏ v ∈ insert a S, φ v (R.ev v h)) (dec R a p) =
      φ a p.1 * (boxOutside R (insert a S)).indicator (fun h => ∏ v ∈ S, φ v (R.ev v h)) p.2.1 := by
  by_cases hp : p.2.1 ∈ boxOutside R (insert a S)
  · rw [Set.indicator_of_mem ((dec_mem_boxOutside_insert_iff R p).2 hp), Set.indicator_of_mem hp, Finset.prod_insert ha, ev_dec]
    congr 1
    exact Finset.prod_congr rfl fun v hv => by rw [ev_dec_ne R (fun e : v = a => ha (e ▸ hv))]
  · rw [Set.indicator_of_notMem (fun h => hp ((dec_mem_boxOutside_insert_iff R p).1 h)), Set.indicator_of_notMem hp, mul_zero]
theorem key_off {a : I} {S : Finset I} (ha : a ∉ S) {X : Type} [CommMonoidWithZero X] (φ : ∀ v, G v → X)
    (p : G a × ComponentKernel R a) : (boxOutside R S).indicator (fun h => ∏ v ∈ S, φ v (R.ev v h)) (dec R a p) =
      (R.Kc a 0 : Set (G a)).indicator (fun _ => 1) p.1 *
        (boxOutside R (insert a S)).indicator (fun h => ∏ v ∈ S, φ v (R.ev v h)) p.2.1 := by
  have e : ∏ v ∈ S, φ v (R.ev v (dec R a p)) = ∏ v ∈ S, φ v (R.ev v p.2.1) :=
    Finset.prod_congr rfl fun v hv => by rw [ev_dec_ne R (fun e : v = a => ha (e ▸ hv))]
  by_cases h1 : p.1 ∈ R.Kc a 0 <;> by_cases h2 : p.2.1 ∈ boxOutside R (insert a S)
  · rw [Set.indicator_of_mem ((dec_mem_boxOutside_iff R ha p).2 ⟨h1, h2⟩), Set.indicator_of_mem h1, Set.indicator_of_mem h2,
      one_mul, e]
  all_goals rw [Set.indicator_of_notMem (fun h => by simp_all [dec_mem_boxOutside_iff R ha p])]
  all_goals simp [h1, h2]
theorem box_lint (μ : Measure H) [μ.IsHaarMeasure] (hμ : μ (boxOutside R ∅) = 1)
    (α : ∀ v, Measure (G v)) [∀ v, (α v).IsHaarMeasure] (hα : ∀ v, α v (R.Kc v 0) = 1)
    (φ : ∀ v, G v → ℝ≥0∞) (hφ : ∀ v, Measurable (φ v)) (S : Finset I) :
    ∫⁻ h, (boxOutside R S).indicator (fun h => ∏ v ∈ S, φ v (R.ev v h)) h ∂μ = ∏ v ∈ S, ∫⁻ g, φ v g ∂α v := by
  induction S using Finset.induction_on with
  | empty => simp [lintegral_indicator (isOpen_boxOutside R ∅).measurableSet, hμ]
  | insert a S ha ih =>
    obtain ⟨β, _, -, hβ⟩ := exists_dec R a μ (α a)
    have hY : Measurable fun b : ComponentKernel R a => (boxOutside R (insert a S)).indicator (fun h => ∏ v ∈ S, φ v (R.ev v h)) b.1 :=
      ((Finset.measurable_prod _ fun v _ => (hφ v).comp (R.ev_cont v).measurable).indicator
        (isOpen_boxOutside R _).measurableSet).comp measurable_subtype_coe
    rw [hβ, lintegral_map_equiv] at ih ⊢
    simp only [coe_decE, key_indicator_prod_insert R ha, key_off R ha] at ih ⊢
    rw [lintegral_prod_mul (measurable_const.indicator (R.CompactOpenSubgroupIsOpen a 0).measurableSet).aemeasurable hY.aemeasurable,
      lintegral_indicator_const (R.CompactOpenSubgroupIsOpen a 0).measurableSet, hα] at ih
    simp only [one_mul] at ih
    rw [lintegral_prod_mul (hφ a).aemeasurable hY.aemeasurable, ih, Finset.prod_insert ha]
theorem box_int (μ : Measure H) [μ.IsHaarMeasure] (hμ : μ (boxOutside R ∅) = 1)
    (α : ∀ v, Measure (G v)) [∀ v, (α v).IsHaarMeasure] (hα : ∀ v, α v (R.Kc v 0) = 1)
    (φ : ∀ v, G v → ℂ) (S : Finset I) :
    ∫ h, (boxOutside R S).indicator (fun h => ∏ v ∈ S, φ v (R.ev v h)) h ∂μ = ∏ v ∈ S, ∫ g, φ v g ∂α v := by
  induction S using Finset.induction_on with
  | empty => simp [integral_indicator (isOpen_boxOutside R ∅).measurableSet, measureReal_def, hμ]
  | insert a S ha ih =>
    obtain ⟨β, _, -, hβ⟩ := exists_dec R a μ (α a)
    rw [hβ, integral_map_equiv] at ih ⊢
    simp only [coe_decE, key_indicator_prod_insert R ha, key_off R ha] at ih ⊢
    set Y : ComponentKernel R a → ℂ := fun b => (boxOutside R (insert a S)).indicator (fun h => ∏ v ∈ S, φ v (R.ev v h)) b.1
    rw [integral_prod_mul (μ := α a) (ν := β) (fun x : G a => (R.Kc a 0 : Set (G a)).indicator (fun _ => (1 : ℂ)) x) Y,
      integral_indicator_const _ (R.CompactOpenSubgroupIsOpen a 0).measurableSet, measureReal_def, hα] at ih
    simp only [ENNReal.toReal_one, one_smul, one_mul] at ih
    rw [integral_prod_mul (μ := α a) (ν := β) (φ a) Y, ih, Finset.prod_insert ha]
end meas
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N K : Subgroup G}
open Classical in
def rep' (N K : Subgroup G) (q : DoubleCoset.Quotient (N : Set G) K) : G :=
  if q = DoubleCoset.mk N K 1 then 1 else q.out
def rep (N K : Subgroup G) (g : G) : G := rep' N K (DoubleCoset.mk N K g)
theorem mk_rep' (q : DoubleCoset.Quotient (N : Set G) K) : DoubleCoset.mk N K (rep' N K q) = q := by
  unfold rep'; split_ifs with h
  · exact h.symm
  · exact CompatibilityTheory.DoubleCoset.out_eq' _ _ q
theorem rep_cov (g : G) : ∃ x ∈ N, ∃ k ∈ K, g = x * rep N K g * k := by
  obtain ⟨x, hx, k, hk, e⟩ := (CompatibilityTheory.DoubleCoset.eq N K _ _).1 (mk_rep' (N := N) (K := K) (DoubleCoset.mk N K g))
  exact ⟨x, hx, k, hk, e⟩
theorem rep_mul {x k : G} (hx : x ∈ N) (hk : k ∈ K) (g : G) : rep N K (x * g * k) = rep N K g := by
  unfold rep; congr 1; exact ((CompatibilityTheory.DoubleCoset.eq N K _ _).2 ⟨x, hx, k, hk, rfl⟩).symm
theorem rep_mul_eq_one_of_mem {x k : G} (hx : x ∈ N) (hk : k ∈ K) : rep N K (x * k) = 1 := by
  have : rep N K (x * 1 * k) = rep N K 1 := rep_mul hx hk 1
  rw [mul_one] at this; rw [this, rep, rep', if_pos rfl]
variable (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
include hN ho hc
theorem isCompact_setOf_val_mem : IsCompact {x : N | x.1 ∈ K} :=
  hN.isClosedEmbedding_subtypeVal.isCompact_preimage hc
theorem isHaarMeasure_normalised_inter : (normalizedHaar N {x | x.1 ∈ K}).IsHaarMeasure ∧ normalizedHaar N {x | x.1 ∈ K} {x | x.1 ∈ K} = 1 := by
  have := locallyCompactSpace_closed_subgroup hN
  exact normalizedHaar_spec_of_isCompact_isOpen (isCompact_setOf_val_mem hN ho hc) (ho.preimage continuous_subtype_val) ⟨1, K.one_mem⟩
theorem volQ_ne_zero₂ (t : G) : doubleCosetVolume N K t ≠ 0 := by
  have := locallyCompactSpace_closed_subgroup hN
  have := (isHaarMeasure_normalised_inter hN ho hc).1
  exact (IsOpen.measure_ne_zero _ ((ho.preimage (by fun_prop : Continuous fun x : G => t⁻¹ * x * t)).preimage
    continuous_subtype_val) ⟨1, by simp⟩)
theorem volQ_ne_top₂ (t : G) : doubleCosetVolume N K t ≠ ⊤ := by
  have := locallyCompactSpace_closed_subgroup hN
  have := (isHaarMeasure_normalised_inter hN ho hc).1
  have hc' : IsCompact {x : N | t⁻¹ * x.1 * t ∈ K} := by
    show IsCompact (Subtype.val ⁻¹' {x : G | t⁻¹ * x * t ∈ K})
    refine hN.isClosedEmbedding_subtypeVal.isCompact_preimage ?_
    have : {x : G | t⁻¹ * x * t ∈ K} = (fun y => t * y * t⁻¹) '' K := by
      ext x; constructor
      · intro h; exact ⟨_, h, by group⟩
      · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
    rw [this]; exact hc.image (by fun_prop)
  exact hc'.measure_lt_top.ne
theorem volQ_one₂ : doubleCosetVolume N K 1 = 1 := by
  simpa [doubleCosetVolume] using (isHaarMeasure_normalised_inter hN ho hc).2
theorem volQ_mul_mul_eq (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) {x k : G} (hx : x ∈ N) (hk : k ∈ K) (t : G) :
    doubleCosetVolume N K (x * t * k) = doubleCosetVolume N K t := by
  have := (isHaarMeasure_normalised_inter hN ho hc).1
  have e : {y : N | (x * t * k)⁻¹ * y.1 * (x * t * k) ∈ K} =
      (fun y : N => y * ⟨x, hx⟩) ⁻¹' ((fun y : N => ⟨x, hx⟩⁻¹ * y) ⁻¹' {y : N | t⁻¹ * y.1 * t ∈ K}) := by
    ext y
    show (x * t * k)⁻¹ * y.1 * (x * t * k) ∈ K ↔ t⁻¹ * (x⁻¹ * (y.1 * x)) * t ∈ K
    have : (x * t * k)⁻¹ * y.1 * (x * t * k) = k⁻¹ * (t⁻¹ * (x⁻¹ * (y.1 * x)) * t) * k := by group
    rw [this]
    constructor
    · intro h
      have e2 : k * (k⁻¹ * (t⁻¹ * (x⁻¹ * (y.1 * x)) * t) * k) * k⁻¹ = t⁻¹ * (x⁻¹ * (y.1 * x)) * t := by group
      rw [← e2]; exact K.mul_mem (K.mul_mem hk h) (K.inv_mem hk)
    · intro h; exact K.mul_mem (K.mul_mem (K.inv_mem hk) h) hk
  unfold doubleCosetVolume
  rw [e, measure_preimage_mul_right, measure_preimage_mul]
def bruhatFunction (N K : Subgroup G) (g : G) : ℝ≥0 :=
  (rep N K g • (K : Set G)).indicator (fun _ => (doubleCosetVolume N K (rep N K g)).toNNReal⁻¹) g
theorem coe_bru_eq_indicator (g : G) : (bruhatFunction N K g : ℝ≥0∞) = (rep N K g • (K : Set G)).indicator (fun _ => (doubleCosetVolume N K (rep N K g))⁻¹) g := by
  unfold bruhatFunction indicator; split_ifs
  · rw [ENNReal.coe_inv (by simpa [ENNReal.toNNReal_eq_zero_iff] using ⟨volQ_ne_zero₂ hN ho hc _, volQ_ne_top₂ hN ho hc _⟩),
      ENNReal.coe_toNNReal (volQ_ne_top₂ hN ho hc _)]
  · rfl
omit hN ho hc in
theorem bru_mul_of_mem_right (g : G) {k : G} (hk : k ∈ K) : bruhatFunction N K (g * k) = bruhatFunction N K g := by
  have e : rep N K (g * k) = rep N K g := by simpa using rep_mul (N := N) N.one_mem hk g
  have hi : g * k ∈ rep N K g • (K : Set G) ↔ g ∈ rep N K g • (K : Set G) := by
    simp only [mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨y, hy, h⟩; exact ⟨y * k⁻¹, K.mul_mem hy (K.inv_mem hk), by rw [← mul_assoc, h, mul_inv_cancel_right]⟩
    · rintro ⟨y, hy, h⟩; exact ⟨y * k, K.mul_mem hy hk, by rw [← mul_assoc, h]⟩
  unfold bruhatFunction; rw [e]
  by_cases h : g ∈ rep N K g • (K : Set G)
  · rw [indicator_of_mem (hi.2 h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt hi.1 h), indicator_of_notMem h]
theorem isLocallyConstant_bru : IsLocallyConstant (bruhatFunction N K) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [(ho.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp : x⁻¹ * x ∈ K)] with y hy
  rw [← mul_inv_cancel_left x y]; exact bru_mul_of_mem_right x hy
theorem continuous_bru : Continuous (bruhatFunction N K) := (isLocallyConstant_bru hN ho hc).continuous
theorem bru_mul_eq_indicator {x k : G} (hx : x ∈ N) (hk : k ∈ K) : bruhatFunction N K (x * k) = (K : Set G).indicator (fun _ => 1) x := by
  unfold bruhatFunction; rw [rep_mul_eq_one_of_mem hx hk, volQ_one₂ hN ho hc, one_smul]
  by_cases h : x ∈ K
  · rw [indicator_of_mem (K.mul_mem h hk), indicator_of_mem h]; simp
  · rw [indicator_of_notMem fun h' => h (by simpa using K.mul_mem h' (K.inv_mem hk)), indicator_of_notMem h]
theorem bru_eq_one_of_mem {k : G} (hk : k ∈ K) : bruhatFunction N K k = 1 := by
  simpa using bru_mul_eq_indicator hN ho hc N.one_mem hk
theorem lintegral_bruhatFunction_eq_one (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) (g : G) :
    ∫⁻ u : N, bruhatFunction N K (u.1 * g) ∂normalizedHaar N {x | x.1 ∈ K} = 1 := by
  have := locallyCompactSpace_closed_subgroup hN
  have := (isHaarMeasure_normalised_inter hN ho hc).1
  obtain ⟨x, hx, k, hk, e⟩ := rep_cov (N := N) (K := K) g
  set r := rep N K g
  have h1 : ∀ u : N, rep N K (u.1 * g) = r := fun u => by simpa using rep_mul (N := N) u.2 K.one_mem g
  have h2 : (fun u : N => (bruhatFunction N K (u.1 * g) : ℝ≥0∞)) =
      ((fun y : N => y * ⟨x, hx⟩) ⁻¹' {y : N | r⁻¹ * y.1 * r ∈ K}).indicator (fun _ => (doubleCosetVolume N K r)⁻¹) := by
    funext u
    rw [coe_bru_eq_indicator hN ho hc, h1]
    have hi : u.1 * g ∈ r • (K : Set G) ↔ u ∈ (fun y : N => y * ⟨x, hx⟩) ⁻¹' {y : N | r⁻¹ * y.1 * r ∈ K} := by
      show u.1 * g ∈ r • (K : Set G) ↔ r⁻¹ * (u.1 * x) * r ∈ K
      rw [e, mem_smul_set]
      constructor
      · rintro ⟨y, hy, h⟩
        have : r⁻¹ * (u.1 * x) * r = y * k⁻¹ := by
          rw [smul_eq_mul] at h
          calc r⁻¹ * (u.1 * x) * r = r⁻¹ * (u.1 * (x * r * k)) * k⁻¹ := by group
            _ = y * k⁻¹ := by rw [← h]; group
        rw [this]; exact K.mul_mem hy (K.inv_mem hk)
      · intro h
        exact ⟨r⁻¹ * (u.1 * x) * r * k, K.mul_mem h hk, by rw [smul_eq_mul]; group⟩
    by_cases h : u.1 * g ∈ r • (K : Set G)
    · rw [indicator_of_mem h, indicator_of_mem (hi.1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hi.2 h)]
  have hm : MeasurableSet {y : N | r⁻¹ * y.1 * r ∈ K} :=
    (ho.preimage (by fun_prop : Continuous fun y : N => r⁻¹ * y.1 * r)).measurableSet
  rw [h2, lintegral_indicator_const ((measurable_mul_const _) hm), measure_preimage_mul_right]
  exact ENNReal.inv_mul_cancel (volQ_ne_zero₂ hN ho hc r) (volQ_ne_top₂ hN ho hc r)
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N K : Subgroup G}
theorem mem_rep'_smul {q : DoubleCoset.Quotient (N : Set G) K} {g : G} (h : g ∈ rep' N K q • (K : Set G)) :
    DoubleCoset.mk N K g = q := by
  obtain ⟨k, hk, rfl⟩ := h
  exact (((CompatibilityTheory.DoubleCoset.eq N K (rep' N K q) (rep' N K q * k)).2 ⟨1, N.one_mem, k, hk, by simp⟩).symm).trans
    (mk_rep' q)
theorem isOpen_smul_subgroup (ho : IsOpen (K : Set G)) (r : G) : IsOpen (r • (K : Set G)) := by
  rw [← Set.image_smul]; exact isOpenMap_mul_left r _ ho
theorem countable_doubleCosetQuotient (ho : IsOpen (K : Set G)) : Countable (DoubleCoset.Quotient (N : Set G) K) := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun q => rep' N K q • (K : Set G)) ?_
    (fun q => isOpen_smul_subgroup ho _) (fun q => ⟨rep' N K q, 1, K.one_mem, mul_one _⟩)
  intro a b hab
  exact Set.disjoint_left.2 fun g ha hb => hab ((mem_rep'_smul ha).symm.trans (mem_rep'_smul hb))
variable (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
include hN ho hc
theorem bru_mul_eq_tsum_indicator (φ : G → ℝ≥0∞) (g : G) : (bruhatFunction N K g : ℝ≥0∞) * φ g =
    ∑' q, (rep' N K q • (K : Set G)).indicator (fun g => (doubleCosetVolume N K (rep' N K q))⁻¹ * φ g) g := by
  rw [tsum_eq_single (DoubleCoset.mk N K g) fun q hq => indicator_of_notMem (fun h => hq (mem_rep'_smul h).symm) _,
    coe_bru_eq_indicator hN ho hc]
  by_cases h : g ∈ rep' N K (DoubleCoset.mk N K g) • (K : Set G)
  · rw [indicator_of_mem (show g ∈ rep N K g • (K : Set G) from h), indicator_of_mem h]; rfl
  · rw [indicator_of_notMem (show g ∉ rep N K g • (K : Set G) from h), indicator_of_notMem h, zero_mul]
theorem bru_mul_eq_tsum_indicator_complex (F : G → ℂ) (g : G) : ((bruhatFunction N K g : ℝ) : ℂ) * F g =
    ∑' q, (rep' N K q • (K : Set G)).indicator (fun g => ((doubleCosetVolume N K (rep' N K q)).toReal : ℂ)⁻¹ * F g) g := by
  rw [tsum_eq_single (DoubleCoset.mk N K g) fun q hq => indicator_of_notMem (fun h => hq (mem_rep'_smul h).symm) _]
  unfold bruhatFunction
  by_cases h : g ∈ rep' N K (DoubleCoset.mk N K g) • (K : Set G)
  · rw [indicator_of_mem (show g ∈ rep N K g • (K : Set G) from h), indicator_of_mem h]
    simp only [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal, Complex.ofReal_inv]; rfl
  · rw [indicator_of_notMem (show g ∉ rep N K g • (K : Set G) from h), indicator_of_notMem h]; simp
theorem lintegral_indicator_smul_subgroup (μ : Measure G) [μ.IsHaarMeasure] (hμ : μ K = 1) (r : G) (φ : G → ℝ≥0∞) :
    ∫⁻ g, (r • (K : Set G)).indicator φ g ∂μ = ∫⁻ k : K, φ (r * k.1) ∂normalizedHaar K univ := by
  rw [← lintegral_mul_left_eq_self _ r]
  have : (fun x => (r • (K : Set G)).indicator φ (r * x)) = (K : Set G).indicator (fun x => φ (r * x)) := by
    funext x
    by_cases h : x ∈ (K : Set G)
    · rw [indicator_of_mem h, indicator_of_mem (show r * x ∈ r • (K : Set G) from Set.smul_mem_smul_set h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show r * x ∉ r • (K : Set G) from fun h' => h ((Set.smul_mem_smul_set_iff).1 h'))]
  rw [this, lintegral_indicator ho.measurableSet, setLIntegral_K μ ho hc hμ]
theorem integral_indicator_smul_subgroup (μ : Measure G) [μ.IsHaarMeasure] (hμ : μ K = 1) (r : G) (φ : G → ℂ) :
    ∫ g, (r • (K : Set G)).indicator φ g ∂μ = ∫ k : K, φ (r * k.1) ∂normalizedHaar K univ := by
  rw [← integral_mul_left_eq_self _ r]
  have : (fun x => (r • (K : Set G)).indicator φ (r * x)) = (K : Set G).indicator (fun x => φ (r * x)) := by
    funext x
    by_cases h : x ∈ (K : Set G)
    · rw [indicator_of_mem h, indicator_of_mem (show r * x ∈ r • (K : Set G) from Set.smul_mem_smul_set h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show r * x ∉ r • (K : Set G) from fun h' => h ((Set.smul_mem_smul_set_iff).1 h'))]
  rw [this, integral_indicator ho.measurableSet, setIntegral_K μ ho hc hμ]
omit hN ho hc in
theorem out_rep' (q : DoubleCoset.Quotient (N : Set G) K) : ∃ x ∈ N, ∃ k ∈ K, q.out = x * rep' N K q * k :=
  (CompatibilityTheory.DoubleCoset.eq N K _ _).1 ((mk_rep' q).trans (CompatibilityTheory.DoubleCoset.out_eq' N K q).symm)
theorem term_eq (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) {F : G → ℂ}
    (hNF : ∀ u ∈ N, ∀ g, F (u * g) = F g) (q : DoubleCoset.Quotient (N : Set G) K) :
    doubleCosetVolume N K q.out = doubleCosetVolume N K (rep' N K q) ∧
    (∀ φ : ℂ → ℝ≥0∞, ∫⁻ k : K, φ (F (q.out * k.1)) ∂normalizedHaar K univ =
      ∫⁻ k : K, φ (F (rep' N K q * k.1)) ∂normalizedHaar K univ) ∧
    ∫ k : K, F (q.out * k.1) ∂normalizedHaar K univ = ∫ k : K, F (rep' N K q * k.1) ∂normalizedHaar K univ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  obtain ⟨x, hx, k0, hk0, e⟩ := out_rep' q
  have e2 : ∀ k : K, F (q.out * k.1) = F (rep' N K q * ((⟨k0, hk0⟩ : K) * k).1) := fun k => by
    rw [e]; simp only [mul_assoc]; rw [hNF x hx]; rfl
  refine ⟨by rw [e, volQ_mul_mul_eq hN ho hc hR hx hk0], fun φ => ?_, ?_⟩
  · simp only [e2]; exact lintegral_mul_left_eq_self (fun k : K => φ (F (rep' N K q * k.1))) ⟨k0, hk0⟩
  · simp only [e2]; exact integral_mul_left_eq_self (fun k : K => F (rep' N K q * k.1)) ⟨k0, hk0⟩
omit hN ho hc in
theorem meas_rk (r : G) : Measurable fun k : K => r * k.1 := (continuous_const.mul continuous_subtype_val).measurable
theorem nrm_eq (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) (μ : Measure G) [μ.IsHaarMeasure] (hμ : μ K = 1)
    {F : G → ℂ} (hF : Measurable F) (hNF : ∀ u ∈ N, ∀ g, F (u * g) = F g) :
    ∫⁻ g, (bruhatFunction N K g : ℝ≥0∞) * ‖F g‖ₑ ∂μ = doubleCosetNormIntegral N K F := by
  have := countable_doubleCosetQuotient (N := N) ho
  rw [lintegral_congr fun g => bru_mul_eq_tsum_indicator hN ho hc (fun g => ‖F g‖ₑ) g,
    lintegral_tsum fun q => ((hF.enorm.const_mul _).indicator (isOpen_smul_subgroup ho _).measurableSet).aemeasurable]
  refine tsum_congr fun q => ?_
  obtain ⟨h1, h2, -⟩ := term_eq hN ho hc hR hNF q
  rw [lintegral_indicator_smul_subgroup hN ho hc μ hμ, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (volQ_ne_zero₂ hN ho hc _)), h1, h2 (fun z => ‖z‖ₑ)]
omit hN ho hc in
theorem enorm_term (t : ℝ≥0∞) (h0 : t ≠ 0) (ht : t ≠ ⊤) (z : ℂ) : ‖(t.toReal : ℂ)⁻¹ * z‖ₑ = t⁻¹ * ‖z‖ₑ := by
  rw [← ofReal_norm, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht),
    ENNReal.ofReal_toReal ht, ofReal_norm]
theorem int_eq (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) (μ : Measure G) [μ.IsHaarMeasure] (hμ : μ K = 1)
    {F : G → ℂ} (hF : Measurable F) (hNF : ∀ u ∈ N, ∀ g, F (u * g) = F g) (hfin : doubleCosetNormIntegral N K F < ⊤) :
    ∫ g, ((bruhatFunction N K g : ℝ) : ℂ) * F g ∂μ = doubleCosetIntegral N K F := by
  have := countable_doubleCosetQuotient (N := N) ho
  rw [integral_congr_ae (ae_of_all _ fun g => bru_mul_eq_tsum_indicator_complex hN ho hc F g)]
  have hm : ∀ q, Measurable ((rep' N K q • (K : Set G)).indicator
      (fun g => ((doubleCosetVolume N K (rep' N K q)).toReal : ℂ)⁻¹ * F g)) :=
    fun q => (measurable_const.mul hF).indicator (isOpen_smul_subgroup ho _).measurableSet
  have hn : ∀ q g, ‖(rep' N K q • (K : Set G)).indicator (fun g => ((doubleCosetVolume N K (rep' N K q)).toReal : ℂ)⁻¹ * F g) g‖ₑ =
      (rep' N K q • (K : Set G)).indicator (fun g => (doubleCosetVolume N K (rep' N K q))⁻¹ * ‖F g‖ₑ) g := fun q g => by
    rw [enorm_indicator_eq_indicator_enorm]
    congr 1; funext g
    exact enorm_term _ (volQ_ne_zero₂ hN ho hc _) (volQ_ne_top₂ hN ho hc _) _
  have hsum : ∑' q, ∫⁻ g, ‖(rep' N K q • (K : Set G)).indicator
      (fun g => ((doubleCosetVolume N K (rep' N K q)).toReal : ℂ)⁻¹ * F g) g‖ₑ ∂μ = doubleCosetNormIntegral N K F := by
    simp only [hn]
    rw [← lintegral_tsum fun q => ((hF.enorm.const_mul _).indicator (isOpen_smul_subgroup ho _).measurableSet).aemeasurable,
      ← lintegral_congr fun g => bru_mul_eq_tsum_indicator hN ho hc (fun g => ‖F g‖ₑ) g]
    exact nrm_eq hN ho hc hR μ hμ hF hNF
  rw [integral_tsum (fun q => (hm q).aestronglyMeasurable) (by rw [hsum]; exact hfin.ne)]
  unfold doubleCosetIntegral
  refine tsum_congr fun q => ?_
  obtain ⟨h1, -, h3⟩ := term_eq hN ho hc hR hNF q
  rw [integral_indicator_smul_subgroup hN ho hc μ hμ, integral_const_mul, h1, h3]
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
section rinv
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [MeasurableSpace A] [BorelSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B]
theorem isMulRightInvariant_snd_of_prod (α : Measure A) [α.IsHaarMeasure] (β : Measure B) [SFinite β] [SFinite α]
    [MeasurableMul₂ (A × B)] (h : (α.prod β).IsMulRightInvariant) : β.IsMulRightInvariant := by
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : A)
  have h0 : α C ≠ 0 := (Measure.measure_pos_of_nonempty_interior α ⟨1, mem_interior_iff_mem_nhds.2 hC1⟩).ne'
  have h1 : α C ≠ ⊤ := hC.measure_lt_top.ne
  refine ⟨fun b => Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (measurable_mul_const b) hS]
  have e : (fun p : A × B => p * (1, b)) ⁻¹' (C ×ˢ S) = C ×ˢ ((fun y => y * b) ⁻¹' S) := by
    ext p; simp
  have := measure_preimage_mul_right (α.prod β) (1, b) (C ×ˢ S)
  rw [e, Measure.prod_prod, Measure.prod_prod] at this
  exact (ENNReal.mul_right_inj h0 h1).1 this
theorem isMulRightInvariant_fst_of_prod (α : Measure A) [SFinite α] (β : Measure B) [β.IsHaarMeasure] [SFinite β]
    [LocallyCompactSpace B] [MeasurableMul₂ (A × B)] (h : (α.prod β).IsMulRightInvariant) : α.IsMulRightInvariant := by
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : B)
  have h0 : β C ≠ 0 := (Measure.measure_pos_of_nonempty_interior β ⟨1, mem_interior_iff_mem_nhds.2 hC1⟩).ne'
  have h1 : β C ≠ ⊤ := hC.measure_lt_top.ne
  refine ⟨fun a => Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (measurable_mul_const a) hS]
  have e : (fun p : A × B => p * (a, 1)) ⁻¹' (S ×ˢ C) = ((fun y => y * a) ⁻¹' S) ×ˢ C := by
    ext p; simp
  have := measure_preimage_mul_right (α.prod β) (a, 1) (S ×ˢ C)
  rw [e, Measure.prod_prod, Measure.prod_prod] at this
  exact (ENNReal.mul_left_inj h0 h1).1 this
theorem isMulRightInvariant_of_map₂ {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X]
    (e : A ≃ₜ* X) (P : Measure A) (h : (Measure.map e P).IsMulRightInvariant) : P.IsMulRightInvariant := by
  refine ⟨fun a => ?_⟩
  have he : Measurable e := e.continuous.measurable
  have hs : Measurable e.symm := e.symm.continuous.measurable
  have e1 : P = Measure.map e.symm (Measure.map e P) := by
    rw [Measure.map_map hs he]; simp
  have e2 : (fun x => x * a) = e.symm ∘ (fun y => y * e a) ∘ e := by funext x; simp
  conv_rhs => rw [e1]
  rw [e2, ← Measure.map_map hs ((measurable_mul_const _).comp he), ← Measure.map_map (measurable_mul_const _) he,
    map_mul_right_eq_self]
end rinv
section sub
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H) (Nv : ∀ v, Subgroup (G v))
def ComponentwiseUnipotent : Subgroup H := ⨅ v, (Nv v).comap (R.ev v)
theorem mem_componentwiseUnipotent {h : H} : h ∈ ComponentwiseUnipotent R Nv ↔ ∀ v, R.ev v h ∈ Nv v := Subgroup.mem_iInf
theorem isClosed_NH (hNv : ∀ v, IsClosed (Nv v : Set (G v))) : IsClosed (ComponentwiseUnipotent R Nv : Set H) := by
  have : (ComponentwiseUnipotent R Nv : Set H) = ⋂ v, R.ev v ⁻¹' (Nv v) := by ext h; simp [mem_componentwiseUnipotent]
  rw [this]; exact isClosed_iInter fun v => (hNv v).preimage (R.ev_cont v)
theorem emb_mem_componentwiseUnipotent (v : I) {g : G v} (hg : g ∈ Nv v) : R.emb v g ∈ ComponentwiseUnipotent R Nv := by
  refine (mem_componentwiseUnipotent R Nv).2 fun w => ?_
  by_cases hw : w = v
  · subst hw; rwa [R.ev_emb]
  · rw [R.ev_ne v w g hw]; exact one_mem _
def subRestrictedProduct (hNv : ∀ v, IsClosed (Nv v : Set (G v))) [T2Space H] : LocalHarmonicAnalysis.RestrictedProductData I (fun v => Nv v) (ComponentwiseUnipotent R Nv) where
  Kc v m := (R.Kc v m).comap (Nv v).subtype
  CompactOpenSubgroupIsOpen v m := (R.CompactOpenSubgroupIsOpen v m).preimage continuous_subtype_val
  CompactOpenSubgroupIsCompact v m := (hNv v).isClosedEmbedding_subtypeVal.isCompact_preimage (R.CompactOpenSubgroupIsCompact v m)
  CompactOpenSubgroupBasis v U hU := by
    obtain ⟨U', hU', hs⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨m, hm⟩ := R.CompactOpenSubgroupBasis v U' hU'
    exact ⟨m, fun k hk => hs (hm k.1 hk)⟩
  ev v := ((R.ev v).comp (ComponentwiseUnipotent R Nv).subtype).codRestrict (Nv v) fun h => (mem_componentwiseUnipotent R Nv).1 h.2 v
  ev_cont v := ((R.ev_cont v).comp continuous_subtype_val).subtype_mk _
  emb v := ((R.emb v).comp (Nv v).subtype).codRestrict (ComponentwiseUnipotent R Nv) fun g => emb_mem_componentwiseUnipotent R Nv v g.2
  emb_cont v := ((R.emb_cont v).comp continuous_subtype_val).subtype_mk _
  ev_emb v g := Subtype.ext (R.ev_emb v g.1)
  ev_ne v v' g h := Subtype.ext (R.ev_ne v v' g.1 h)
  ext h h' e := Subtype.ext (R.ext _ _ fun v => congrArg Subtype.val (e v))
  ae h := R.ae h.1
  box_cpt m := (isClosed_NH R Nv hNv).isClosedEmbedding_subtypeVal.isCompact_preimage (R.box_cpt m)
  box_open m hm := (R.box_open m hm).preimage continuous_subtype_val
  basis U hU := by
    obtain ⟨U', hU', hs⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨m, hm1, hm⟩ := R.basis U' hU'
    exact ⟨m, hm1, fun h hh => hs (hm h.1 hh)⟩
theorem subRestrictedProduct_ev (hNv : ∀ v, IsClosed (Nv v : Set (G v))) [T2Space H] (v : I) (h : ComponentwiseUnipotent R Nv) :
    ((subRestrictedProduct R Nv hNv).ev v h).1 = R.ev v h.1 := rfl
theorem subRestrictedProduct_Kc_zero (hNv : ∀ v, IsClosed (Nv v : Set (G v))) [T2Space H] (v : I) :
    ((subRestrictedProduct R Nv hNv).Kc v 0 : Set (Nv v)) = {x | x.1 ∈ R.Kc v 0} := rfl
end sub
open Classical in
theorem fp_split {I M : Type} [CommMonoidWithZero M] [Nontrivial M] (ψ : I → M) (S : Finset I)
    (hfin : (Function.mulSupport ψ).Finite) (h01 : ∀ v ∉ S, ψ v = 1 ∨ ψ v = 0) :
    ∏ᶠ v, ψ v = if ∀ v ∉ S, ψ v = 1 then ∏ v ∈ S, ψ v else 0 := by
  classical
  split_ifs with h
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hv => by by_contra c; exact hv (h v c)
  · simp only [not_forall] at h
    obtain ⟨v, hv, h1⟩ := h
    have h0 : ψ v = 0 := (h01 v hv).resolve_left h1
    rw [finprod_eq_prod ψ hfin]
    exact Finset.prod_eq_zero (hfin.mem_toFinset.2 (by rw [Function.mem_mulSupport, h0]; exact zero_ne_one)) h0
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
variable {I : Type} [DecidableEq I] {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H)
def bad (h : H) : Finset I := (Filter.eventually_cofinite.1 (R.ae h)).toFinset
theorem mem_boxOutside_of_bad_subset (h : H) (S : Finset I) (hS : bad R h ⊆ S) : h ∈ boxOutside R S := fun v hv => by
  by_contra c; exact hv (hS ((Set.Finite.mem_toFinset _).2 c))
theorem boxOutside_mono {S T : Finset I} (h : S ⊆ T) : boxOutside R S ⊆ boxOutside R T := fun x hx v hv => hx v fun m => hv (h m)
theorem mul_mem_boxOutside {S : Finset I} {x k : H} (hx : x ∈ boxOutside R S) (hk : k ∈ boxOutside R ∅) : x * k ∈ boxOutside R S := fun v hv => by
  rw [map_mul]; exact mul_mem (hx v hv) (hk v (Finset.notMem_empty v))
theorem fp_eq_prod {M : Type} [CommMonoid M] (ψ : ∀ v, G v → M) {S : Finset I}
    (hψ : ∀ v ∉ S, ∀ k ∈ R.Kc v 0, ψ v k = 1) {h : H} (hh : h ∈ boxOutside R S) :
    ∏ᶠ v, ψ v (R.ev v h) = ∏ v ∈ S, ψ v (R.ev v h) :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    by_contra c; exact hv (hψ v c _ (hh v c))
theorem fp_cont {M : Type} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] (ψ : ∀ v, G v → M)
    (hc : ∀ v, Continuous (ψ v)) (T0 : Finset I) (hψ : ∀ v ∉ T0, ∀ k ∈ R.Kc v 0, ψ v k = 1) :
    Continuous fun h => ∏ᶠ v, ψ v (R.ev v h) := by
  refine continuous_iff_continuousAt.2 fun h0 => ?_
  set T := T0 ∪ bad R h0
  have hU : {h | h0⁻¹ * h ∈ boxOutside R ∅} ∈ 𝓝 h0 :=
    ((isOpen_boxOutside R ∅).preimage (continuous_const_mul _)).mem_nhds (by simpa [boxOutside] using fun v _ => (R.Kc v 0).one_mem)
  refine ((continuous_finset_prod T fun v _ => (hc v).comp (R.ev_cont v)).continuousAt).congr ?_
  filter_upwards [hU] with h hh
  have : h ∈ boxOutside R T := by
    rw [← mul_inv_cancel_left h0 h]
    exact mul_mem_boxOutside R (mem_boxOutside_of_bad_subset R h0 T Finset.subset_union_right) hh
  exact (fp_eq_prod R ψ (fun v hv => hψ v fun m => hv (Finset.mem_union_left _ m)) this).symm
theorem enorm_fprod {ι : Type} (s : Finset ι) (f : ι → ℂ) : ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.coe_finset_prod]
theorem boxOutside_empty : boxOutside R ∅ = {h | ∀ v, R.ev v h ∈ R.Kc v ((fun _ => 0) v)} := by ext h; simp [boxOutside]
section meas
variable [∀ v, LocallyCompactSpace (G v)] [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)]
  [∀ v, BorelSpace (G v)] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] (Nv : ∀ v, Subgroup (G v)) (hNv : ∀ v, IsClosed (Nv v : Set (G v)))
theorem haarH : (normalizedHaar H (boxOutside R ∅)).IsHaarMeasure ∧ normalizedHaar H (boxOutside R ∅) (boxOutside R ∅) = 1 :=
  normalizedHaar_spec_of_isCompact_isOpen (by rw [boxOutside_empty]; exact R.box_cpt _) (isOpen_boxOutside R ∅) ⟨1, fun v _ => by simp⟩
theorem isHaarMeasure_normalised_local (v : I) : (normalizedHaar (G v) (R.Kc v 0)).IsHaarMeasure ∧ normalizedHaar (G v) (R.Kc v 0) (R.Kc v 0) = 1 :=
  normalizedHaar_spec_of_isCompact_isOpen (R.CompactOpenSubgroupIsCompact v 0) (R.CompactOpenSubgroupIsOpen v 0) ⟨1, (R.Kc v 0).one_mem⟩
def bf (h : H) : ℝ≥0 := ∏ᶠ v, bruhatFunction (Nv v) (R.Kc v 0) (R.ev v h)
def FiniteProductFunction₂ (F : ∀ v, G v → ℂ) (h : H) : ℂ := ∏ᶠ v, F v (R.ev v h)
include hNv
theorem bru_eq_one_of_mem_Kc_zero (v : I) : ∀ k ∈ R.Kc v 0, bruhatFunction (Nv v) (R.Kc v 0) k = 1 := fun k hk =>
  bru_eq_one_of_mem (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0) hk
theorem continuous_bf : Continuous (bf R Nv) :=
  fp_cont R _ (fun v => continuous_bru (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0)) ∅ fun v _ => bru_eq_one_of_mem_Kc_zero R Nv hNv v
theorem bf_eq_one_of_mem_offS {h : H} (hh : h ∈ boxOutside R ∅) : bf R Nv h = 1 := by
  rw [bf, fp_eq_prod R _ (fun v _ => bru_eq_one_of_mem_Kc_zero R Nv hNv v) hh, Finset.prod_empty]
theorem lintegral_bf_eq_one (hR : ∀ v, (normalizedHaar (Nv v) {x | x.1 ∈ R.Kc v 0}).IsMulRightInvariant) (x : H) :
    ∫⁻ u : ComponentwiseUnipotent R Nv, (bf R Nv (u.1 * x) : ℝ≥0∞) ∂normalizedHaar (ComponentwiseUnipotent R Nv) (boxOutside (subRestrictedProduct R Nv hNv) ∅) = 1 := by
  have := locallyCompactSpace_closed_subgroup (isClosed_NH R Nv hNv)
  have : ∀ v, LocallyCompactSpace (Nv v) := fun v => locallyCompactSpace_closed_subgroup (hNv v)
  set R' := subRestrictedProduct R Nv hNv
  obtain ⟨h1, h2⟩ := haarH R'
  have hα : ∀ v, (normalizedHaar (Nv v) {x | x.1 ∈ R.Kc v 0}).IsHaarMeasure := fun v =>
    (isHaarMeasure_normalised_inter (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0)).1
  set T := bad R x
  have hT : ∀ v ∉ T, R.ev v x ∈ R.Kc v 0 := fun v hv => mem_boxOutside_of_bad_subset R x T le_rfl v hv
  have key : ∀ u : ComponentwiseUnipotent R Nv, (bf R Nv (u.1 * x) : ℝ≥0∞) = (boxOutside R' T).indicator
      (fun u => ∏ v ∈ T, (bruhatFunction (Nv v) (R.Kc v 0) ((R'.ev v u).1 * R.ev v x) : ℝ≥0∞)) u := fun u => by
    have e1 : ∀ v, R.ev v (u.1 * x) = (R'.ev v u).1 * R.ev v x := fun v => map_mul _ _ _
    have hK : ∀ v ∉ T, bruhatFunction (Nv v) (R.Kc v 0) (R.ev v (u.1 * x)) =
        (R.Kc v 0 : Set (G v)).indicator (fun _ => 1) (R'.ev v u).1 := fun v hv => by
      rw [e1]; exact bru_mul_eq_indicator (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0) (R'.ev v u).2 (hT v hv)
    have hsplit := fp_split (fun v => bruhatFunction (Nv v) (R.Kc v 0) (R.ev v (u.1 * x))) T
      ((bad R (u.1 * x)).finite_toSet.subset fun v hv => by
        by_contra c
        exact hv (bru_eq_one_of_mem_Kc_zero R Nv hNv v _ (mem_boxOutside_of_bad_subset R (u.1 * x) _ le_rfl v c)))
      (fun v hv => by rw [hK v hv]; by_cases h : (R'.ev v u).1 ∈ R.Kc v 0 <;> simp [h])
    rw [bf, hsplit]
    by_cases hu : u ∈ boxOutside R' T
    · rw [indicator_of_mem hu, if_pos fun v hv => by rw [hK v hv, indicator_of_mem (show (R'.ev v u).1 ∈ (R.Kc v 0 : Set (G v)) from hu v hv)], ENNReal.coe_finset_prod]
      simp only [e1]
    · rw [indicator_of_notMem hu, if_neg fun h => hu fun v hv => ?_, ENNReal.coe_zero]
      have := h v hv
      rw [hK v hv] at this
      by_contra c
      rw [indicator_of_notMem (show (R'.ev v u).1 ∉ (R.Kc v 0 : Set (G v)) from c)] at this
      exact zero_ne_one this
  rw [lintegral_congr key, box_lint R' _ h2 (fun v => normalizedHaar (Nv v) {x | x.1 ∈ R.Kc v 0})
    (fun v => (isHaarMeasure_normalised_inter (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0)).2)
    (fun v (n : Nv v) => (bruhatFunction (Nv v) (R.Kc v 0) (n.1 * R.ev v x) : ℝ≥0∞))
    (fun v => (ENNReal.continuous_coe.comp ((continuous_bru (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0)).comp
      (continuous_subtype_val.mul continuous_const))).measurable)]
  exact Finset.prod_eq_one fun v _ => lintegral_bruhatFunction_eq_one (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0) (hR v) _
end meas
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open NumberField MeasureTheory
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def SmoothedVectorOfApproximation (m : BorelRadicalQuotientMeasure E n) : Prop := ∀ σ, IsCusp m σ → ∀ α ∈ UnitaryTestFunctions _, ∀ v : AdelicOddUnitary E n → ℂ, Measurable v →
  (∀ γ ∈ ΓG E n, ∀ g, v (γ * g) = v g) →
  (∀ ε : ENNReal, 0 < ε → ∃ φ' ∈ σ, eLpNorm (v - φ') 2 (m.μ.restrict m.D) < ε) → SmV m σ (LocalHarmonicAnalysis.CuspFormDecay.cv m.μ α v)
def AllSmoothedVectorOfApproximation : Prop := ForallCMCharacterAndMeasure fun _ _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorOfApproximation m
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
namespace GlobalInducedSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def pLv (v : V E) : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* LocalSiegelLevi n v := GeneralLinearGroup.map (prf v)
def PP (W : ∀ v : V E, FnL n v) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ℂ := ∏ᶠ v, W v (pLv v h)
def IsRestrictedWhittakerFamily (ψ : UnramifiedTraceCharacter E) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) (W : ∀ v : V E, FnL n v) : Prop :=
  (∀ v, W v ∈ UV ψ π du v) ∧ ∀ᶠ v in cofinite, IsNormalizedSphericalFunction (W v)
def IsFixedByOpenFiniteSubgroup (φ : LA E n → ℂ) : Prop := ∀ᶠ h in 𝓝 (1 : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), rt ((1, h) : LA E n) φ = φ
def WhittakerFlathTheorem : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E)
  (π : AutomorphicRepresentationsGL.Cusp E (Fin n)), 1 ≤ n → AutomorphicRepresentationsGL.Cen π.1 0 → (∀ v, UnitaryLift.IsUnramifiedAdditiveDatum (ψ.at v)) →
  (∀ w, AutomorphicRepresentationsGL.Generic (π.loc w) (ψ.loc w)) ∧
  (∀ φ ∈ π.1, IsFixedByOpenFiniteSubgroup φ → ∀ g : LA E n,
    (fun h => RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ (g.1, h)) ∈ Submodule.span ℂ {P | ∃ W, IsRestrictedWhittakerFamily ψ π false W ∧ P = PP W}) ∧
  ∀ φ ∈ π.1, IsFixedByOpenFiniteSubgroup φ → ∀ W, IsRestrictedWhittakerFamily ψ π false W → ∃ φ' ∈ π.1,
    φ' ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : LA E n) φ) ∧
    ∀ (g : LA E n) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ' (g.1, h) = RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ (g.1, 1) * PP W h
end GlobalInducedSections
end UnitaryWhittaker
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
variable {I : Type} [DecidableEq I] {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H)
  [∀ v, LocallyCompactSpace (G v)] [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)]
  [∀ v, BorelSpace (G v)] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] (Nv : ∀ v, Subgroup (G v)) (hNv : ∀ v, IsClosed (Nv v : Set (G v)))
  (hR : ∀ v, (normalizedHaar (Nv v) {x | x.1 ∈ R.Kc v 0}).IsMulRightInvariant)
  (F : ∀ v, G v → ℂ) (hF : ∀ v, Continuous (F v)) (hNF : ∀ v, ∀ u ∈ Nv v, ∀ g, F v (u * g) = F v g)
  (S0 : Finset I) (hS0 : ∀ v ∉ S0, ∀ k ∈ R.Kc v 0, F v k = 1)
include hS0 in
theorem Ff_eq_prod {S : Finset I} (hS : S0 ⊆ S) {h : H} (hh : h ∈ boxOutside R S) : FiniteProductFunction₂ R F h = ∏ v ∈ S, F v (R.ev v h) :=
  fp_eq_prod R F (fun v hv => hS0 v fun m => hv (hS m)) hh
include hF hS0 in
theorem continuous_Ff : Continuous (FiniteProductFunction₂ R F) := fp_cont R F hF S0 hS0
include hNv in
theorem bf_eq {S : Finset I} {h : H} (hh : h ∈ boxOutside R S) :
    bf R Nv h = ∏ v ∈ S, bruhatFunction (Nv v) (R.Kc v 0) (R.ev v h) :=
  fp_eq_prod R _ (fun v _ => bru_eq_one_of_mem_Kc_zero R Nv hNv v) hh
include hNv hR hF hNF hS0
theorem lintegral_bf_mul_finiteProduct_eq_prod_nrmQ (S : Finset I) (hS : S0 ⊆ S) :
    ∫⁻ h, (boxOutside R S).indicator (fun h => (bf R Nv h : ℝ≥0∞) * ‖FiniteProductFunction₂ R F h‖ₑ) h ∂normalizedHaar H (boxOutside R ∅) =
      ∏ v ∈ S, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) := by
  have := (haarH R).1
  have : ∀ v, (normalizedHaar (G v) (R.Kc v 0)).IsHaarMeasure := fun v => (isHaarMeasure_normalised_local R v).1
  have e : (boxOutside R S).indicator (fun h => (bf R Nv h : ℝ≥0∞) * ‖FiniteProductFunction₂ R F h‖ₑ) = (boxOutside R S).indicator
      (fun h => ∏ v ∈ S, (fun v g => (bruhatFunction (Nv v) (R.Kc v 0) g : ℝ≥0∞) * ‖F v g‖ₑ) v (R.ev v h)) := by
    refine Set.indicator_congr fun h hh => ?_
    rw [bf_eq R Nv hNv hh, Ff_eq_prod R F S0 hS0 hS hh, ENNReal.coe_finset_prod, enorm_fprod, ← Finset.prod_mul_distrib]
  rw [e, box_lint R _ (haarH R).2 (fun v => normalizedHaar (G v) (R.Kc v 0)) (fun v => (isHaarMeasure_normalised_local R v).2)
    (fun v g => (bruhatFunction (Nv v) (R.Kc v 0) g : ℝ≥0∞) * ‖F v g‖ₑ) (fun v =>
    (ENNReal.continuous_coe.comp (continuous_bru (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0))).measurable.mul
      (hF v).measurable.enorm) S]
  exact Finset.prod_congr rfl fun v _ => nrm_eq (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0) (hR v) _ (isHaarMeasure_normalised_local R v).2
    (hF v).measurable (hNF v)
theorem integral_bf_mul_finiteProduct_eq_prod_intQ (S : Finset I) (hS : S0 ⊆ S) (hfin : ∀ v ∈ S, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) < ⊤) :
    ∫ h, (boxOutside R S).indicator (fun h => ((bf R Nv h : ℝ) : ℂ) * FiniteProductFunction₂ R F h) h ∂normalizedHaar H (boxOutside R ∅) =
      ∏ v ∈ S, doubleCosetIntegral (Nv v) (R.Kc v 0) (F v) := by
  have := (haarH R).1
  have : ∀ v, (normalizedHaar (G v) (R.Kc v 0)).IsHaarMeasure := fun v => (isHaarMeasure_normalised_local R v).1
  have e : (boxOutside R S).indicator (fun h => ((bf R Nv h : ℝ) : ℂ) * FiniteProductFunction₂ R F h) = (boxOutside R S).indicator
      (fun h => ∏ v ∈ S, (fun v g => ((bruhatFunction (Nv v) (R.Kc v 0) g : ℝ) : ℂ) * F v g) v (R.ev v h)) := by
    refine Set.indicator_congr fun h hh => ?_
    rw [bf_eq R Nv hNv hh, Ff_eq_prod R F S0 hS0 hS hh, NNReal.coe_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [e, box_int R _ (haarH R).2 (fun v => normalizedHaar (G v) (R.Kc v 0)) (fun v => (isHaarMeasure_normalised_local R v).2)
    (fun v g => ((bruhatFunction (Nv v) (R.Kc v 0) g : ℝ) : ℂ) * F v g) S]
  exact Finset.prod_congr rfl fun v hv => int_eq (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0) (hR v) _ (isHaarMeasure_normalised_local R v).2
    (hF v).measurable (hNF v) (hfin v hv)
theorem measurable_bf_mul_enorm_finiteProduct : Measurable fun h => (bf R Nv h : ℝ≥0∞) * ‖FiniteProductFunction₂ R F h‖ₑ :=
  (ENNReal.continuous_coe.comp (continuous_bf R Nv hNv)).measurable.mul (continuous_Ff R F hF S0 hS0).measurable.enorm
theorem lint_tot [Countable I] : ∫⁻ h, (bf R Nv h : ℝ≥0∞) * ‖FiniteProductFunction₂ R F h‖ₑ ∂normalizedHaar H (boxOutside R ∅) =
    ⨆ S : Finset I, ∏ v ∈ S ∪ S0, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) := by
  have hpt : ∀ h, (bf R Nv h : ℝ≥0∞) * ‖FiniteProductFunction₂ R F h‖ₑ =
      ⨆ S : Finset I, (boxOutside R (S ∪ S0)).indicator (fun h => (bf R Nv h : ℝ≥0∞) * ‖FiniteProductFunction₂ R F h‖ₑ) h := fun h =>
    le_antisymm (le_iSup_of_le (bad R h) (by
      rw [indicator_of_mem (mem_boxOutside_of_bad_subset R h _ Finset.subset_union_left)]))
      (iSup_le fun S => indicator_le_self _ _ h)
  rw [lintegral_congr hpt, lintegral_iSup_directed_of_measurable
    (fun S => (measurable_bf_mul_enorm_finiteProduct R Nv hNv hR F hF hNF S0 hS0).indicator (isOpen_boxOutside R _).measurableSet)
    (fun S T => ⟨S ∪ T, fun h => indicator_le_indicator_of_subset
        (boxOutside_mono R (Finset.union_subset_union Finset.subset_union_left le_rfl)) (fun _ => zero_le) h,
      fun h => indicator_le_indicator_of_subset
        (boxOutside_mono R (Finset.union_subset_union Finset.subset_union_right le_rfl)) (fun _ => zero_le) h⟩)]
  exact iSup_congr fun S => lintegral_bf_mul_finiteProduct_eq_prod_nrmQ R Nv hNv hR F hF hNF S0 hS0 (S ∪ S0) Finset.subset_union_right
theorem tendsto_integral_bf_mul_finiteProduct [Countable I] (hint : Integrable (fun h => ((bf R Nv h : ℝ) : ℂ) * FiniteProductFunction₂ R F h) (normalizedHaar H (boxOutside R ∅)))
    (hfin : ∀ v, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) < ⊤) :
    Tendsto (fun S : Finset I => ∏ v ∈ S ∪ S0, doubleCosetIntegral (Nv v) (R.Kc v 0) (F v)) atTop
      (𝓝 (∫ h, ((bf R Nv h : ℝ) : ℂ) * FiniteProductFunction₂ R F h ∂normalizedHaar H (boxOutside R ∅))) := by
  have := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun (S : Finset I) h => (boxOutside R (S ∪ S0)).indicator (fun h => ((bf R Nv h : ℝ) : ℂ) * FiniteProductFunction₂ R F h) h)
    (fun h => ‖((bf R Nv h : ℝ) : ℂ) * FiniteProductFunction₂ R F h‖)
    (.of_forall fun S => hint.1.indicator (isOpen_boxOutside R _).measurableSet)
    (.of_forall fun S => ae_of_all _ fun h => norm_indicator_le_norm_self _ _) hint.norm
    (ae_of_all _ fun h => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (bad R h)] with S hS
      rw [indicator_of_mem (mem_boxOutside_of_bad_subset R h _ (hS.trans Finset.subset_union_left))]))
  exact this.congr fun S => integral_bf_mul_finiteProduct_eq_prod_intQ R Nv hNv hR F hF hNF S0 hS0 (S ∪ S0) Finset.subset_union_right fun v _ => hfin v
omit hS0 in
theorem nrmQ_ne_zero (v : I) (h0 : F v ≠ 0) : doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) ≠ 0 := by
  have := (isHaarMeasure_normalised_local R v).1
  have ho := R.CompactOpenSubgroupIsOpen v 0
  have hc := R.CompactOpenSubgroupIsCompact v 0
  rw [← nrm_eq (hNv v) ho hc (hR v) _ (isHaarMeasure_normalised_local R v).2 (hF v).measurable (hNF v)]
  obtain ⟨g, hg⟩ : ∃ g, F v g ≠ 0 := by
    by_contra c; exact h0 (funext fun g => not_not.1 fun h => c ⟨g, h⟩)
  obtain ⟨x, hx, k, hk, e⟩ := rep_cov (N := Nv v) (K := R.Kc v 0) g
  set r := rep (Nv v) (R.Kc v 0) g
  have hF' : F v (r * k) ≠ 0 := by rwa [e, mul_assoc, hNF v x hx] at hg
  have hr : rep (Nv v) (R.Kc v 0) r = r := congrArg (rep' _ _) (mk_rep' (N := Nv v) (K := R.Kc v 0) _)
  have hb : bruhatFunction (Nv v) (R.Kc v 0) (r * k) ≠ 0 := by
    rw [bru_mul_of_mem_right r hk, bruhatFunction, hr, indicator_of_mem (show r ∈ r • (R.Kc v 0 : Set (G v)) from
      ⟨1, (R.Kc v 0).one_mem, mul_one r⟩)]
    simp [ENNReal.toNNReal_eq_zero_iff, volQ_ne_top₂ (hNv v) ho hc, volQ_ne_zero₂ (hNv v) ho hc]
  have hcont : Continuous fun g => (bruhatFunction (Nv v) (R.Kc v 0) g * ‖F v g‖₊ : ℝ≥0) :=
    (continuous_bru (hNv v) ho hc).mul (hF v).nnnorm
  have e2 : (fun g => (bruhatFunction (Nv v) (R.Kc v 0) g : ℝ≥0∞) * ‖F v g‖ₑ) =
      fun g => ((bruhatFunction (Nv v) (R.Kc v 0) g * ‖F v g‖₊ : ℝ≥0) : ℝ≥0∞) := by
    funext g; rw [ENNReal.coe_mul]; rfl
  rw [e2]
  refine ((lintegral_pos_iff_support (ENNReal.continuous_coe.comp hcont).measurable).2
    (((isOpen_compl_singleton).preimage (ENNReal.continuous_coe.comp hcont)).measure_pos _ ⟨r * k, ?_⟩)).ne'
  simp [hb, hF']
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
theorem unfold_l (N Γ : Subgroup X) (hN : IsClosed (N : Set X)) [Countable Γ] (hΓN : Γ ≤ N) (μ : Measure X) [μ.IsHaarMeasure] {DN : Set X}
    (hDN : IsFundamentalDomain Γ DN μ) (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {E : Set N}
    (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (hE1 : ν E = 1) {B : X → ℝ≥0∞} (hB : Measurable B)
    {κ : ℝ≥0∞} (hκ : ∀ x, ∫⁻ u, B (u.1 * x) ∂ν = κ) {F : X → ℝ≥0∞} (hF : Measurable F)
    (hNF : ∀ u ∈ N, ∀ x, F (u * x) = F x) : κ * ∫⁻ x in DN, F x ∂μ = ∫⁻ x, B x * F x ∂μ := by
  have := locallyCompactSpace_closed_subgroup hN
  have : ν.IsInvInvariant := haar_inv_of_right ν
  have hr : AbstractUnfolding.RepsOf Γ N (fun _ : Unit => (1 : X)) :=
    ⟨fun _ => Γ.one_mem, fun γ hγ => ⟨(), by simpa using hΓN hγ, fun _ _ => rfl⟩⟩
  refine Eq.trans ?_ (AbstractUnfolding.unfold_lint hDN hE hE1 hr (m := fun x => B x * F x) (hB.mul hF))
  rw [← lintegral_const_mul _ hF]
  refine lintegral_congr fun g => ?_
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  simp only [one_mul]
  simp only [hNF _ (Subtype.property _)]
  rw [← hκ g]; exact (lintegral_mul_const (F g) (hB.comp (measurable_subtype_coe.mul_const g))).symm
def invariantMeasurableSpace (N : Subgroup X) : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ ∀ u ∈ N, ∀ x, u * x ∈ A ↔ x ∈ A
  measurableSet_empty := ⟨MeasurableSet.empty, by simp⟩
  measurableSet_compl A h := ⟨h.1.compl, fun u hu x => by simp [h.2 u hu x]⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun u hu x => by simp [fun i => (h i).2 u hu x]⟩
theorem invariantMeasurableSpace_le (N : Subgroup X) : invariantMeasurableSpace N ≤ (inferInstance : MeasurableSpace X) := fun _ h => h.1
theorem unfold_i (N Γ : Subgroup X) (hN : IsClosed (N : Set X)) [Countable Γ] (hΓN : Γ ≤ N) (μ : Measure X) [μ.IsHaarMeasure] {DN : Set X}
    (hDN : IsFundamentalDomain Γ DN μ) (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {E : Set N}
    (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (hE1 : ν E = 1) {B : X → ℝ≥0} (hB : Measurable B)
    {κ : ℝ≥0∞} (hκ : ∀ x, ∫⁻ u, (B (u.1 * x) : ℝ≥0∞) ∂ν = κ) (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤)
    {Φ : X → ℂ} (hΦ : Measurable Φ) (hNΦ : ∀ u ∈ N, ∀ x, Φ (u * x) = Φ x) :
    ∫ x in DN, Φ x ∂μ = (κ.toReal)⁻¹ * ∫ x, ((B x : ℝ) : ℂ) * Φ x ∂μ := by
  have hm : Measurable[invariantMeasurableSpace N] Φ := fun T hT => ⟨hΦ hT, fun u hu x => by simp [hNΦ u hu x]⟩
  have := locallyCompactSpace_closed_subgroup hN
  have hsm : StronglyMeasurable[invariantMeasurableSpace N] Φ := hm.stronglyMeasurable
  have htr : (μ.restrict DN).trim (invariantMeasurableSpace_le N) = (κ⁻¹ • μ.withDensity fun x => (B x : ℝ≥0∞)).trim (invariantMeasurableSpace_le N) := by
    refine @Measure.ext X (invariantMeasurableSpace N) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq (invariantMeasurableSpace_le N) hA, trim_measurableSet_eq (invariantMeasurableSpace_le N) hA, Measure.restrict_apply hA.1, Measure.smul_apply,
      withDensity_apply _ hA.1, smul_eq_mul]
    have := unfold_l N Γ hN hΓN μ hDN ν hE hE1 hB.coe_nnreal_ennreal hκ
      (measurable_one.indicator hA.1) (F := A.indicator 1) fun u hu x => by
        by_cases h : x ∈ A
        · rw [indicator_of_mem h, indicator_of_mem ((hA.2 u hu x).2 h)]; rfl
        · rw [indicator_of_notMem h, indicator_of_notMem (mt (hA.2 u hu x).1 h)]
    rw [lintegral_indicator_one hA.1, Measure.restrict_apply hA.1] at this
    have e2 : ∫⁻ a in A, (B a : ℝ≥0∞) ∂μ = ∫⁻ x, (B x : ℝ≥0∞) * A.indicator 1 x ∂μ := by
      rw [← lintegral_indicator hA.1]; congr 1; funext x; by_cases h : x ∈ A <;> simp [h]
    rw [e2, ← this, ← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
  rw [integral_trim (invariantMeasurableSpace_le N) hsm, htr, ← integral_trim (invariantMeasurableSpace_le N) hsm, integral_smul_measure,
    integral_withDensity_eq_integral_smul hB, ENNReal.toReal_inv]
  simp only [NNReal.smul_def, Complex.real_smul]
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {Gi Gf : Subgroup X} (e : Gi × Gf ≃ₜ* X) (he : ∀ p, e p = p.1.1 * p.2.1)
include he
theorem Gi_closed : IsClosed (Gi : Set X) := by
  have : (Gi : Set X) = e '' {p | p.2 = 1} := by
    ext x; constructor
    · intro hx; exact ⟨(⟨x, hx⟩, 1), rfl, by rw [he]; simp⟩
    · rintro ⟨p, hp, rfl⟩; rw [he, show p.2 = 1 from hp]; simp
  rw [this]; exact e.toHomeomorph.isClosedMap _ (isClosed_eq continuous_snd continuous_const)
theorem isClosed_Gf : IsClosed (Gf : Set X) := by
  have : (Gf : Set X) = e '' {p | p.1 = 1} := by
    ext x; constructor
    · intro hx; exact ⟨(1, ⟨x, hx⟩), rfl, by rw [he]; simp⟩
    · rintro ⟨p, hp, rfl⟩; rw [he, show p.1 = 1 from hp]; simp
  rw [this]; exact e.toHomeomorph.isClosedMap _ (isClosed_eq continuous_fst continuous_const)
theorem e_symm_mul (p : Gi × Gf) (x : X) : e.symm (e p * x) = p * e.symm x := by
  rw [← e.apply_symm_apply x, ← map_mul, e.symm_apply_apply, e.symm_apply_apply]
variable (N : Subgroup X) (Nf : Subgroup Gf) (hNe : ∀ (y : Gi) (z : Gf), y.1 * z.1 ∈ N ↔ y.1 ∈ N ∧ z.1 ∈ N)
  (hNf : ∀ z : Gf, z.1 ∈ N ↔ z ∈ Nf)
include hNe hNf
theorem mem_sym (u : N) : (e.symm u.1).1.1 ∈ N ∧ (e.symm u.1).2 ∈ Nf := by
  have := (hNe (e.symm u.1).1 (e.symm u.1).2).1 (by rw [← he, e.apply_symm_apply]; exact u.2)
  exact ⟨this.1, (hNf _).1 this.2⟩
def eNM : N.subgroupOf Gi × Nf ≃* N where
  toFun p := ⟨e (p.1.1, p.2.1), by rw [he]; exact (hNe _ _).2 ⟨p.1.2, (hNf _).2 p.2.2⟩⟩
  invFun u := (⟨(e.symm u.1).1, (mem_sym e he N Nf hNe hNf u).1⟩, ⟨(e.symm u.1).2, (mem_sym e he N Nf hNe hNf u).2⟩)
  left_inv p := by
    have := e.symm_apply_apply (p.1.1, p.2.1)
    ext
    · exact congrArg (fun q => q.1.1) this
    · exact congrArg (fun q => q.2.1) this
  right_inv u := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by
    show e ((p.1 * q.1).1, (p.2 * q.2).1) = e (p.1.1, p.2.1) * e (q.1.1, q.2.1)
    rw [← map_mul]; rfl)
def eN : N.subgroupOf Gi × Nf ≃ₜ* N :=
  { eNM e he N Nf hNe hNf with
    continuous_toFun := (e.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    continuous_invFun := (((continuous_fst.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _)) }
theorem eN_val_eq (p : N.subgroupOf Gi × Nf) : (eN e he N Nf hNe hNf p).1 = e (p.1.1, p.2.1) := rfl
omit he hNe hNf in
theorem haar_smul_map {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A]
    [BorelSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    [LocallyCompactSpace B] [SecondCountableTopology B] (f : A ≃ₜ* B) (P : Measure A) [P.IsHaarMeasure]
    (μ : Measure B) [μ.IsHaarMeasure] : ∃ s : ℝ≥0∞, s ≠ 0 ∧ s ≠ ⊤ ∧ μ = s • Measure.map f P := by
  have := f.isHaarMeasure_map P
  have h := Measure.isMulLeftInvariant_eq_smul μ (Measure.map f P)
  refine ⟨_, fun h0 => ?_, ENNReal.coe_ne_top, by rw [← ENNReal.smul_def]; exact h⟩
  rw [ENNReal.coe_eq_zero] at h0
  rw [h0, zero_smul] at h
  exact (Measure.IsOpenPosMeasure.open_pos (μ := μ) Set.univ isOpen_univ Set.univ_nonempty) (by rw [h]; rfl)
section glob
variable {I : Type} [DecidableEq I] {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (R : LocalHarmonicAnalysis.RestrictedProductData I G Gf) (Nv : ∀ v, Subgroup (G v)) (hNv : ∀ v, IsClosed (Nv v : Set (G v)))
omit hNf in
theorem isMulRightInvariant_components (hNc : IsClosed (N : Set X)) (hNR : ∀ ν : Measure N, ν.IsHaarMeasure → ν.IsMulRightInvariant)
    (hNf : ∀ z : Gf, z.1 ∈ N ↔ z ∈ ComponentwiseUnipotent R Nv) :
    (haarAny (N.subgroupOf Gi)).IsMulRightInvariant ∧
      (normalizedHaar (ComponentwiseUnipotent R Nv) (boxOutside (subRestrictedProduct R Nv hNv) ∅)).IsMulRightInvariant ∧
      ∀ v, (normalizedHaar (Nv v) {x | x.1 ∈ R.Kc v 0}).IsMulRightInvariant := by
  have := locallyCompactSpace_closed_subgroup (Gi_closed e he)
  have := locallyCompactSpace_closed_subgroup (isClosed_Gf e he)
  have := locallyCompactSpace_closed_subgroup hNc
  have := locallyCompactSpace_closed_subgroup (isClosed_NH R Nv hNv)
  have : ∀ v, LocallyCompactSpace (Nv v) := fun v => locallyCompactSpace_closed_subgroup (hNv v)
  have : LocallyCompactSpace (N.subgroupOf Gi) := locallyCompactSpace_closed_subgroup (hNc.preimage continuous_subtype_val)
  set R' := subRestrictedProduct R Nv hNv
  have := (haarH R').1
  set P := (haarAny (N.subgroupOf Gi)).prod (normalizedHaar (ComponentwiseUnipotent R Nv) (boxOutside R' ∅))
  have := (eN e he N (ComponentwiseUnipotent R Nv) hNe hNf).isHaarMeasure_map P
  have hP : P.IsMulRightInvariant := isMulRightInvariant_of_map₂ (eN e he N (ComponentwiseUnipotent R Nv) hNe hNf) P (hNR _ this)
  refine ⟨isMulRightInvariant_fst_of_prod _ _ hP, isMulRightInvariant_snd_of_prod _ _ hP, fun v => ?_⟩
  have := (isHaarMeasure_normalised_inter (hNv v) (R.CompactOpenSubgroupIsOpen v 0) (R.CompactOpenSubgroupIsCompact v 0)).1
  obtain ⟨β, _, _, hβ⟩ := exists_dec R' v (normalizedHaar (ComponentwiseUnipotent R Nv) (boxOutside R' ∅)) (normalizedHaar (Nv v) {x | x.1 ∈ R.Kc v 0})
  have hr := isMulRightInvariant_snd_of_prod _ _ hP
  rw [hβ, coe_decE] at hr
  exact isMulRightInvariant_fst_of_prod _ β (isMulRightInvariant_of_map₂ (dec R' v) _ hr)
def GlobalBruhatFunction (β : Gi → ℝ≥0) (x : X) : ℝ≥0 := β (e.symm x).1 * bf R Nv (e.symm x).2
omit hNf in
theorem lintegral_Bg_eq_one (hNc : IsClosed (N : Set X)) (hNf : ∀ z : Gf, z.1 ∈ N ↔ z ∈ ComponentwiseUnipotent R Nv) (β : Gi → ℝ≥0)
    (hβm : Measurable β) (hβ : ∀ y, ∫⁻ a : N.subgroupOf Gi, (β (a.1 * y) : ℝ≥0∞) ∂haarAny _ = 1)
    (hR : ∀ v, (normalizedHaar (Nv v) {x | x.1 ∈ R.Kc v 0}).IsMulRightInvariant) (x : X) :
    ∫⁻ u : N, (GlobalBruhatFunction e R Nv β (u.1 * x) : ℝ≥0∞) ∂Measure.map (eN e he N (ComponentwiseUnipotent R Nv) hNe hNf)
      ((haarAny (N.subgroupOf Gi)).prod (normalizedHaar (ComponentwiseUnipotent R Nv) (boxOutside (subRestrictedProduct R Nv hNv) ∅))) = 1 := by
  have := locallyCompactSpace_closed_subgroup (isClosed_Gf e he)
  have := locallyCompactSpace_closed_subgroup (isClosed_NH R Nv hNv)
  have := locallyCompactSpace_closed_subgroup (Gi_closed e he)
  have : LocallyCompactSpace (N.subgroupOf Gi) := locallyCompactSpace_closed_subgroup (hNc.preimage continuous_subtype_val)
  have : ∀ v, LocallyCompactSpace (Nv v) := fun v => locallyCompactSpace_closed_subgroup (hNv v)
  have := (haarH (subRestrictedProduct R Nv hNv)).1
  rw [show Measure.map (eN e he N (ComponentwiseUnipotent R Nv) hNe hNf) _ = Measure.map
    (eN e he N (ComponentwiseUnipotent R Nv) hNe hNf).toHomeomorph.toMeasurableEquiv _ from rfl, lintegral_map_equiv]
  have e1 : ∀ p : N.subgroupOf Gi × ComponentwiseUnipotent R Nv, (GlobalBruhatFunction e R Nv β (((eN e he N (ComponentwiseUnipotent R Nv) hNe hNf).toHomeomorph.toMeasurableEquiv p).1 * x) : ℝ≥0∞) =
      (β (p.1.1 * (e.symm x).1) : ℝ≥0∞) * (bf R Nv (p.2.1 * (e.symm x).2) : ℝ≥0∞) := fun p => by
    show ((β (e.symm (e (p.1.1, p.2.1) * x)).1 * bf R Nv (e.symm (e (p.1.1, p.2.1) * x)).2 : ℝ≥0) : ℝ≥0∞) = _
    rw [e_symm_mul e he, ENNReal.coe_mul]; rfl
  rw [lintegral_congr e1]
  refine (lintegral_prod_mul (f := fun a : N.subgroupOf Gi => (β (a.1 * (e.symm x).1) : ℝ≥0∞))
    (g := fun b : ComponentwiseUnipotent R Nv => (bf R Nv (b.1 * (e.symm x).2) : ℝ≥0∞)) ?_ ?_).trans ?_
  · exact (hβm.coe_nnreal_ennreal.comp (measurable_subtype_coe.mul_const _)).aemeasurable
  · exact ((ENNReal.continuous_coe.comp (continuous_bf R Nv hNv)).measurable.comp
      (measurable_subtype_coe.mul_const _)).aemeasurable
  · rw [hβ, lintegral_bf_eq_one R Nv hNv hR, one_mul]
end glob
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {Gi Gf : Subgroup X} (e : Gi × Gf ≃ₜ* X) (he : ∀ p, e p = p.1.1 * p.2.1)
  {I : Type} [DecidableEq I] {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (R : LocalHarmonicAnalysis.RestrictedProductData I G Gf) (Nv : ∀ v, Subgroup (G v)) (hNv : ∀ v, IsClosed (Nv v : Set (G v)))
  (N : Subgroup X) (hNc : IsClosed (N : Set X)) (hNe : ∀ (y : Gi) (z : Gf), y.1 * z.1 ∈ N ↔ y.1 ∈ N ∧ z.1 ∈ N)
  (hNf : ∀ z : Gf, z.1 ∈ N ↔ z ∈ ComponentwiseUnipotent R Nv) (hNR : ∀ ν : Measure N, ν.IsHaarMeasure → ν.IsMulRightInvariant)
  (Γ : Subgroup X) [Countable Γ] (hΓN : Γ ≤ N) (νq : Measure N) [νq.IsHaarMeasure] (E : Set N)
  (hE : IsFundamentalDomain (Γ.subgroupOf N) E νq) (hE1 : νq E = 1)
  (μ : Measure X) [μ.IsHaarMeasure] (DN : Set X) (hDN : IsFundamentalDomain Γ DN μ)
  (β : Gi → ℝ≥0) (hβc : Continuous β) (hβ : ∀ y, ∫⁻ a : N.subgroupOf Gi, (β (a.1 * y) : ℝ≥0∞) ∂haarAny _ = 1)
include he hNv hNc hNe hNf hNR hΓN hE hE1 hDN hβc hβ
theorem glob_ident : ∃ c0 : ℝ≥0∞, c0 ≠ 0 ∧ c0 ≠ ⊤ ∧ ∀ (Φ f : X → ℂ) (F : ∀ v, G v → ℂ),
    Continuous (fun y : Gi => f y.1) → (∀ u ∈ N, u ∈ Gi → ∀ y ∈ Gi, f (u * y) = f y) →
    (∀ v, ∀ u ∈ Nv v, ∀ g, F v (u * g) = F v g) → Continuous (FiniteProductFunction₂ R F) →
    (∀ (y : Gi) (x : Gf), Φ (y.1 * x.1) = f y.1 * ∏ᶠ v, F v (R.ev v x)) →
    ∫⁻ g in DN, ‖Φ g‖ₑ ∂μ = c0 * (∫⁻ y : Gi, (β y : ℝ≥0∞) * ‖f y.1‖ₑ ∂haarAny Gi) *
      (∫⁻ z, (bf R Nv z : ℝ≥0∞) * ‖FiniteProductFunction₂ R F z‖ₑ ∂normalizedHaar Gf (boxOutside R ∅)) ∧
    ∫ g in DN, Φ g ∂μ = c0.toReal * (∫ y : Gi, ((β y : ℝ) : ℂ) * f y.1 ∂haarAny Gi) *
      (∫ z, ((bf R Nv z : ℝ) : ℂ) * FiniteProductFunction₂ R F z ∂normalizedHaar Gf (boxOutside R ∅)) := by
  have := locallyCompactSpace_closed_subgroup (Gi_closed e he)
  have := locallyCompactSpace_closed_subgroup (isClosed_Gf e he)
  have := locallyCompactSpace_closed_subgroup hNc
  have : ∀ v, LocallyCompactSpace (Nv v) := fun v => locallyCompactSpace_closed_subgroup (hNv v)
  have := locallyCompactSpace_closed_subgroup (isClosed_NH R Nv hNv)
  have : LocallyCompactSpace (N.subgroupOf Gi) := locallyCompactSpace_closed_subgroup (hNc.preimage continuous_subtype_val)
  obtain ⟨-, -, hR⟩ := isMulRightInvariant_components e he N hNe R Nv hNv hNc hNR hNf
  have := (haarH R).1
  have := (haarH (subRestrictedProduct R Nv hNv)).1
  set P := (haarAny Gi).prod (normalizedHaar Gf (boxOutside R ∅))
  obtain ⟨s, hs0, hst, hμ⟩ := haar_smul_map e P μ
  set Q := (haarAny (N.subgroupOf Gi)).prod (normalizedHaar (ComponentwiseUnipotent R Nv) (boxOutside (subRestrictedProduct R Nv hNv) ∅))
  obtain ⟨t, ht0, htt, hνq⟩ := haar_smul_map (eN e he N (ComponentwiseUnipotent R Nv) hNe hNf) Q νq
  have := hNR νq inferInstance
  set Bn := GlobalBruhatFunction e R Nv β
  have hBc : Continuous Bn := (hβc.comp (continuous_fst.comp e.symm.continuous)).mul
    ((continuous_bf R Nv hNv).comp (continuous_snd.comp e.symm.continuous))
  have hκ : ∀ x, ∫⁻ u : N, (Bn (u.1 * x) : ℝ≥0∞) ∂νq = t := fun x => by
    rw [hνq, lintegral_smul_measure, lintegral_Bg_eq_one e he N hNe R Nv hNv hNc hNf β hβc.measurable hβ hR, smul_eq_mul, mul_one]
  refine ⟨t⁻¹ * s, mul_ne_zero (ENNReal.inv_ne_zero.2 htt) hs0, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ht0) hst, ?_⟩
  intro Φ f F hf hfN hFN hFf hΦ
  have hΦe : ∀ x, Φ x = f (e.symm x).1.1 * FiniteProductFunction₂ R F (e.symm x).2 := fun x => by
    conv_lhs => rw [← e.apply_symm_apply x, he]
    exact hΦ _ _
  have hΦc : Continuous Φ := by
    rw [funext hΦe]
    exact (hf.comp (continuous_fst.comp e.symm.continuous)).mul (hFf.comp (continuous_snd.comp e.symm.continuous))
  have hΦN : ∀ u ∈ N, ∀ x, Φ (u * x) = Φ x := fun u hu x => by
    obtain ⟨h1, h2⟩ := mem_sym e he N (ComponentwiseUnipotent R Nv) hNe hNf ⟨u, hu⟩
    set p := e.symm u
    have hu' : e p = u := e.apply_symm_apply u
    rw [hΦe, hΦe, ← hu', e_symm_mul e he]
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    rw [hfN _ h1 p.1.2 _ (e.symm x).1.2]
    congr 1
    unfold FiniteProductFunction₂; refine finprod_congr fun v => ?_
    rw [map_mul, hFN v _ ((mem_componentwiseUnipotent R Nv).1 h2 v)]
  have hmP : Measure.map e P = Measure.map e.toHomeomorph.toMeasurableEquiv P := rfl
  have hL1 := unfold_l N Γ hNc hΓN μ hDN νq hE hE1 hBc.measurable.coe_nnreal_ennreal hκ (F := fun x => ‖Φ x‖ₑ)
    hΦc.measurable.enorm (fun u hu x => by rw [hΦN u hu x])
  have hL2 : ∫⁻ x, (Bn x : ℝ≥0∞) * ‖Φ x‖ₑ ∂μ = s * ((∫⁻ y : Gi, (β y : ℝ≥0∞) * ‖f y.1‖ₑ ∂haarAny Gi) *
      ∫⁻ z, (bf R Nv z : ℝ≥0∞) * ‖FiniteProductFunction₂ R F z‖ₑ ∂normalizedHaar Gf (boxOutside R ∅)) := by
    rw [hμ, lintegral_smul_measure, hmP, lintegral_map_equiv, smul_eq_mul]
    congr 1
    rw [← lintegral_prod_mul (f := fun y : Gi => (β y : ℝ≥0∞) * ‖f y.1‖ₑ)
      (g := fun z : Gf => (bf R Nv z : ℝ≥0∞) * ‖FiniteProductFunction₂ R F z‖ₑ)
      (hβc.measurable.coe_nnreal_ennreal.mul hf.measurable.enorm).aemeasurable
      ((continuous_bf R Nv hNv).measurable.coe_nnreal_ennreal.mul hFf.measurable.enorm).aemeasurable]
    refine lintegral_congr fun p => ?_
    show (Bn (e p) : ℝ≥0∞) * ‖Φ (e p)‖ₑ = _
    rw [hΦe]; simp only [Bn, GlobalBruhatFunction, e.symm_apply_apply, ENNReal.coe_mul, enorm_mul]; ring
  refine ⟨?_, ?_⟩
  · calc ∫⁻ g in DN, ‖Φ g‖ₑ ∂μ = t⁻¹ * (t * ∫⁻ g in DN, ‖Φ g‖ₑ ∂μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 htt, one_mul]
      _ = _ := by rw [hL1, hL2]; ring
  · have hI1 := unfold_i N Γ hNc hΓN μ hDN νq hE hE1 hBc.measurable hκ ht0 htt hΦc.measurable hΦN
    have hI2 : ∫ x, ((Bn x : ℝ) : ℂ) * Φ x ∂μ = s.toReal * ((∫ y : Gi, ((β y : ℝ) : ℂ) * f y.1 ∂haarAny Gi) *
        ∫ z, ((bf R Nv z : ℝ) : ℂ) * FiniteProductFunction₂ R F z ∂normalizedHaar Gf (boxOutside R ∅)) := by
      rw [hμ, integral_smul_measure, hmP, integral_map_equiv, ← integral_prod_mul, Complex.real_smul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show ((Bn (e p) : ℝ) : ℂ) * Φ (e p) = _
      rw [hΦe]; simp only [Bn, GlobalBruhatFunction, e.symm_apply_apply, NNReal.coe_mul, Complex.ofReal_mul]; ring
    rw [hI1, hI2, ENNReal.toReal_mul, ENNReal.toReal_inv]; push_cast; ring
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
theorem enorm_nn (b : ℝ≥0) : ‖((b : ℝ) : ℂ)‖ₑ = (b : ℝ≥0∞) := by
  rw [← ofReal_norm]; simp
theorem prod_le_tprod_one {I : Type} (B : I → ℝ) (hB1 : ∀ v, 1 ≤ B v) (hBs : Summable fun v => B v - 1)
    (S : Finset I) : ∏ v ∈ S, B v ≤ ∏' v, B v := by
  have hm : Multipliable B := by
    have := multipliable_one_add_of_summable (f := fun v => B v - 1)
      (by simpa [Real.norm_of_nonneg (sub_nonneg.2 (hB1 _))] using hBs)
    simpa using this
  refine ge_of_tendsto hm.hasProd (Filter.eventually_atTop.2 ⟨S, fun T hT => ?_⟩)
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hT (fun v _ => zero_le_one.trans (hB1 v)) fun v _ _ => hB1 v
theorem sph_one {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] {H : Type} [Group H]
    [TopologicalSpace H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H) {F : ∀ v, G v → ℂ} (hsph : ∀ᶠ v in cofinite, LocalHarmonicAnalysis.Sph (R.Kc v 0) (F v)) :
    ∀ v ∉ (Filter.eventually_cofinite.1 hsph).toFinset, ∀ k ∈ R.Kc v 0, F v k = 1 := fun v hv k hk => by
  have hs : LocalHarmonicAnalysis.Sph (R.Kc v 0) (F v) := by by_contra c; exact hv ((Set.Finite.mem_toFinset _).2 c)
  have := congrFun (hs.2 k hk) 1
  simpa [SymplecticTransfer.rt, hs.1] using this
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {Gi Gf : Subgroup X} (e : Gi × Gf ≃ₜ* X) (he : ∀ p, e p = p.1.1 * p.2.1)
  {I : Type} [Countable I] [DecidableEq I] {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (R : LocalHarmonicAnalysis.RestrictedProductData I G Gf) (Nv : ∀ v, Subgroup (G v)) (hNv : ∀ v, IsClosed (Nv v : Set (G v)))
  (N : Subgroup X) (hNc : IsClosed (N : Set X)) (hNe : ∀ (y : Gi) (z : Gf), y.1 * z.1 ∈ N ↔ y.1 ∈ N ∧ z.1 ∈ N)
  (hNf : ∀ z : Gf, z.1 ∈ N ↔ z ∈ ComponentwiseUnipotent R Nv) (hNR : ∀ ν : Measure N, ν.IsHaarMeasure → ν.IsMulRightInvariant)
  (Γ : Subgroup X) [Countable Γ] (hΓN : Γ ≤ N) (νq : Measure N) [νq.IsHaarMeasure] (E : Set N)
  (hE : IsFundamentalDomain (Γ.subgroupOf N) E νq) (hE1 : νq E = 1)
  (μ : Measure X) [μ.IsHaarMeasure] (DN : Set X) (hDN : IsFundamentalDomain Γ DN μ)
  (β : Gi → ℝ≥0) (hβc : Continuous β) (hβ : ∀ y, ∫⁻ a : N.subgroupOf Gi, (β (a.1 * y) : ℝ≥0∞) ∂haarAny _ = 1)
include he hNv hNc hNe hNf hNR hΓN hE hE1 hDN hβc hβ
theorem absEuler : ∃ c : ℝ, 0 < c ∧ ∀ (Φ f : X → ℂ) (F : ∀ v, G v → ℂ), Continuous (fun y : Gi => f y.1) →
    (∀ u ∈ N, u ∈ Gi → ∀ y ∈ Gi, f (u * y) = f y) → (∀ v, Continuous (F v)) →
    (∀ v, ∀ u ∈ Nv v, ∀ g, F v (u * g) = F v g) → (∀ᶠ v in cofinite, LocalHarmonicAnalysis.Sph (R.Kc v 0) (F v)) →
    (∀ (y : Gi) (x : Gf), Φ (y.1 * x.1) = f y.1 * ∏ᶠ v, F v (R.ev v x)) →
    (IntegrableOn Φ DN μ → (∃ y ∈ Gi, f y ≠ 0) → (∀ v, F v ≠ 0) →
      Integrable (fun y : Gi => ((β y : ℝ) : ℂ) * f y.1) (haarAny Gi) ∧ (∀ v, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) < ⊤) ∧
      ∃ a, HasProd (fun v => doubleCosetIntegral (Nv v) (R.Kc v 0) (F v)) a ∧
        ∫ g in DN, Φ g ∂μ = c * (∫ y : Gi, ((β y : ℝ) : ℂ) * f y.1 ∂haarAny Gi) * a) ∧
    ∀ B : I → ℝ, (∀ v, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) ≤ ENNReal.ofReal (B v)) → (∀ v, 1 ≤ B v) →
      (Summable fun v => B v - 1) →
      ∫⁻ g in DN, ‖Φ g‖ₑ ∂μ ≤ ENNReal.ofReal c * (∫⁻ y : Gi, (β y : ℝ≥0∞) * ‖f y.1‖ₑ ∂haarAny Gi) *
        ENNReal.ofReal (∏' v, B v) := by
  obtain ⟨c0, hc0, hct, hid⟩ := glob_ident e he R Nv hNv N hNc hNe hNf hNR Γ hΓN νq E hE hE1 μ DN hDN β hβc hβ
  have := locallyCompactSpace_closed_subgroup (Gi_closed e he)
  have := locallyCompactSpace_closed_subgroup (isClosed_Gf e he)
  have := (haarH R).1
  obtain ⟨-, -, hR⟩ := isMulRightInvariant_components e he N hNe R Nv hNv hNc hNR hNf
  refine ⟨c0.toReal, ENNReal.toReal_pos hc0 hct, ?_⟩
  intro Φ f F hf hfN hF hFN hsph hΦ
  set S0 := (Filter.eventually_cofinite.1 hsph).toFinset
  have hS0 := sph_one R hsph
  have hFf := continuous_Ff R F hF S0 hS0
  obtain ⟨hL, hI⟩ := hid Φ f F hf hfN hFN hFf hΦ
  have hP := lint_tot R Nv hNv hR F hF hFN S0 hS0
  have hc : ENNReal.ofReal c0.toReal = c0 := ENNReal.ofReal_toReal hct
  refine ⟨fun hint hfy hF0 => ?_, fun B hB hB1 hBs => ?_⟩
  · have hLt : ∫⁻ g in DN, ‖Φ g‖ₑ ∂μ < ⊤ := hint.2
    set A := ∫⁻ y : Gi, (β y : ℝ≥0∞) * ‖f y.1‖ₑ ∂haarAny Gi
    set Pt := ∫⁻ z, (bf R Nv z : ℝ≥0∞) * ‖FiniteProductFunction₂ R F z‖ₑ ∂normalizedHaar Gf (boxOutside R ∅)
    have hn0 : ∀ v, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) ≠ 0 := fun v => nrmQ_ne_zero R Nv hNv hR F hF hFN v (hF0 v)
    have hA0 : A ≠ 0 := by
      obtain ⟨y, hy, hfy0⟩ := hfy
      obtain ⟨a, ha⟩ : ∃ a : N.subgroupOf Gi, β (a.1 * ⟨y, hy⟩) ≠ 0 := by
        by_contra c
        have := hβ ⟨y, hy⟩
        simp [fun a => not_not.1 fun h => c ⟨a, h⟩] at this
      have hfx : f (a.1.1 * y) ≠ 0 := by
        rwa [hfN _ (Subgroup.mem_subgroupOf.1 a.2) a.1.2 _ hy]
      have hcont : Continuous fun y : Gi => (β y * ‖f y.1‖₊ : ℝ≥0) := hβc.mul hf.nnnorm
      have e2 : A = ∫⁻ y : Gi, ((β y * ‖f y.1‖₊ : ℝ≥0) : ℝ≥0∞) ∂haarAny Gi :=
        lintegral_congr fun y => by rw [ENNReal.coe_mul]; rfl
      rw [e2]
      exact ((lintegral_pos_iff_support (ENNReal.continuous_coe.comp hcont).measurable).2
        (((isOpen_compl_singleton).preimage (ENNReal.continuous_coe.comp hcont)).measure_pos _
          ⟨a.1 * ⟨y, hy⟩, by simp [ha, hfx]⟩)).ne'
    have hP0 : Pt ≠ 0 := by
      rw [hP]
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup _ ∅))
      exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => hn0 v)
    rw [hL] at hLt
    have hcA : c0 * A < ⊤ := ENNReal.lt_top_of_mul_ne_top_left hLt.ne hP0
    have hAt : A < ⊤ := ENNReal.lt_top_of_mul_ne_top_right hcA.ne hc0
    have hPt : Pt < ⊤ := ENNReal.lt_top_of_mul_ne_top_right hLt.ne (mul_ne_zero hc0 hA0)
    have hfin : ∀ v, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) < ⊤ := fun v => by
      refine lt_top_iff_ne_top.2 fun ht => ?_
      have h1 : ∏ w ∈ {v} ∪ S0, doubleCosetNormIntegral (Nv w) (R.Kc w 0) (F w) ≤ Pt := by rw [hP]; exact le_iSup (fun S : Finset I => ∏ w ∈ S ∪ S0, doubleCosetNormIntegral (Nv w) (R.Kc w 0) (F w)) {v}
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_union_left _ (Finset.mem_singleton_self v)), ht,
        ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun w _ => hn0 w)] at h1
      exact hPt.ne (top_le_iff.1 h1)
    have hintf : Integrable (fun z => ((bf R Nv z : ℝ) : ℂ) * FiniteProductFunction₂ R F z) (normalizedHaar Gf (boxOutside R ∅)) := by
      refine ⟨((Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (continuous_bf R Nv hNv))).mul
        hFf).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      simp only [enorm_mul, enorm_nn]; exact hPt
    refine ⟨⟨((Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp hβc)).mul hf).aestronglyMeasurable, ?_⟩,
      hfin, ?_⟩
    · rw [hasFiniteIntegral_iff_enorm]
      simp only [enorm_mul, enorm_nn]; exact hAt
    refine ⟨_, ?_, hI⟩
    refine (tendsto_integral_bf_mul_finiteProduct R Nv hNv hR F hF hFN S0 hS0 hintf hfin).congr' ?_
    filter_upwards [eventually_ge_atTop S0] with S hS
    rw [Finset.union_eq_left.2 hS]
  · rw [hL, hc, hP]
    gcongr
    refine iSup_le fun S => ?_
    calc ∏ v ∈ S ∪ S0, doubleCosetNormIntegral (Nv v) (R.Kc v 0) (F v) ≤ ∏ v ∈ S ∪ S0, ENNReal.ofReal (B v) :=
          Finset.prod_le_prod' fun v _ => hB v
      _ = ENNReal.ofReal (∏ v ∈ S ∪ S0, B v) :=
          (ENNReal.ofReal_prod_of_nonneg fun v _ => zero_le_one.trans (hB1 v)).symm
      _ ≤ ENNReal.ofReal (∏' v, B v) := ENNReal.ofReal_le_ofReal (prod_le_tprod_one B hB1 hBs _)
end UnitaryWhittaker.UnitaryEulerProduct
end
end
