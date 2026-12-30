import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sx
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def LocalOutsideSplitNormalised : Prop := LocalWhittakerBounds₂ → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ∀ n : ℕ, 1 ≤ n → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (sp : Prop), sp → ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ →
  hμ.IsMulLeftInvariant →
  ∃ (C : ℝ) (t₁ : GL (Fin (2 * n + 1)) Q.x.K), t₁.val.IsDiag ∧ (SplitAdditiveCharactersUnramified G Q → C = 1 ∧ t₁ = 1) ∧
  (∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t₁.val a a * (t₁.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t₁.val a a * (t₁.val b b)⁻¹ * y) ≠ 1) ∧ ∀ ζ : Circle,
  ∃ (c : ℂ) (Φ : ((Bool × ℕ+) →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ), c ≠ 0 ∧ (SplitAdditiveCharactersUnramified G Q → c = 1) ∧
    (∃ ω : Q.x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω ∧ (ω Q.D.ϖ : ℂ) = ((ζ : ℂ) ^ (2 * n + 1))⁻¹ ∧ ∀ s, Φ 0 s = c *
      if h : ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ((t₁⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * s * t₁.val)) 0
      then (ω h.choose : ℂ) else 0) ∧ ∀ ν,
      (∃ (ω : _) (E : SplitWhittakerFamily Q (2 * n) (Φ ν)), Q.Test ω (Φ ν) ∧ IsUniformSplitFamily E ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
        ∃ p : E.Ω → grp n sp, Measurable p ∧ E.μ.map p = hμ ∧ ∀ o, E.f o = locMono n sp ζ ν (p o) ∧
          IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((ζ : ℂ) • (p o).val.val) ^ m).trace) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Φ ν) B a y ∧ B ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧
        (Q.x.q : ℝ) ^ a ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧ ∀ r, y r ≤ C * locLen Q.x.q ν) ∧
      (SplitAdditiveCharactersUnramified G Q → ν = 0 → ∀ s, IsPrincipalCongruent s 0 → Φ ν s = 1) ∧
      (∀ r ≤ n, CornerLoc (Φ 0) r (if SplitAdditiveCharactersUnramified G Q then 0 else ⌈C⌉₊)) ∧
      (∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) Q.x.K), x₁ ∈ RamanujanSelberg.KO Q.w _ → x₂ ∈ RamanujanSelberg.KO Q.w _ →
        Φ 0 ((t₁ * x₁ * t₁⁻¹).val⁻¹ * s * (t₁ * x₂ * t₁⁻¹).val) = Φ 0 s) ∧
      ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
        (∀ a₁ a₂ : Fin (2 * n + 1) → ℂ, (∀ b, a₁ b ≠ 0) → (∀ b, a₂ b ≠ 0) →
          ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ Q.w (if p.1 then a₂ else a₁) p.2).prod = symMono sp a₁ a₂ ν) ∧
        ∀ s, Φ ν s = ∑ j, c j * (l j).foldr (fun p F => hkS Q.w p F)
          (fun x => Φ 0 ((x.1 * t₁⁻¹).val⁻¹ * s * (x.2 * t₁⁻¹).val)) (t₁, t₁)

def LocalOutsideInertNormalised : Prop := LocalWhittakerBounds₂ → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ n : ℕ, 1 ≤ n → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QL G),
  IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ (sp : Prop), ¬ sp → ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ →
  hμ.IsMulLeftInvariant →
  ∃ (C : ℝ) (t : GL (Fin (2 * n + 1)) Q.x.K) (c : ℂ)
    (Φ : ((Bool × ℕ+) →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ),
    t.val.IsDiag ∧ (∀ i j, Q.σ (t.val i j) = t.val i j) ∧ c ≠ 0 ∧ (Unr G Q → C = 1 ∧ t = 1 ∧ c = 1) ∧
    (∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
      (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.Dx.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
      ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.Dx.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1) ∧
    (∀ s, Q.InLocalSymmetricSpace s → Φ 0 s = c * if IsPrincipalCongruent (Q.act s t.val) 0 then 1 else 0) ∧ ∀ ν, (∀ p ∈ ν.support, p.1 = false) →
      (∃ (ω : _) (E : ArtinGalois.EllipticWhittakerLocal.Fam Q (2 * n) (Φ ν)), Q.Test ω (Φ ν) ∧ IsUniformInertFamily E ∧
        ∃ p : E.Ω → grp n sp, Measurable p ∧ E.μ.map p = hμ ∧ ∀ o, E.f o = locMono n sp 1 ν (p o) ∧
          IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), InertLocalBounds Q (Φ ν) B a y ∧ B ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧
        (Q.x.q : ℝ) ^ a ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧ ∀ r, y r ≤ C * locLen Q.x.q ν) ∧
      (Unr G Q → ν = 0 → ∀ s, Q.InLocalSymmetricSpace s → IsPrincipalCongruent s 0 → Φ ν s = 1) ∧
      (∀ r ≤ n, ∀ s (u : Matrix (Fin r) (Fin r) Q.x.K), IsPrincipalCongruent u (if Unr G Q then 0 else ⌈C⌉₊) →
        Φ 0 (Q.act s (upperLeftBlockEmbed _ u)) = Φ 0 s) ∧
      (∀ s (x : GL (Fin (2 * n + 1)) Q.x.K), x ∈ RamanujanSelberg.KO Q.w _ → Φ 0 (Q.act s (t * x * t⁻¹).val) = Φ 0 s) ∧
      ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
        (∀ a : Fin (2 * n + 1) → ℂ, (∀ b, a b ≠ 0) →
          ∑ j, c j * ((l j).map fun h => sphericalHeckeEigenvalue₂ Q.w a h).prod = symMono sp a a ν) ∧
        ∀ s, Φ ν s = ∑ j, c j * (l j).foldr (fun h F => hkLoc Q.w h F) (fun x => Φ 0 (Q.act s (x * t⁻¹).val)) t

def CharacterNormalisationSplit : Prop := AdelicConjugationCompatible → ConjugationOnAdelicComponents → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (n : ℕ)
  (v : (places k).V) (h : (places k).split v) (t : RamanujanSelberg.G k (2 * n + 1)), t.val.IsDiag → g.bar t = t →
  (∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : (g.Qs v h).x.K, ‖y‖ ≤ 1 → (g.Qs v h).D.ψ ((cpt (g.Qs v h).w t).val a a * ((cpt (g.Qs v h).w t).val b b)⁻¹ * y) = 1) ∧
    ∃ y : (g.Qs v h).x.K, ‖y‖ ≤ (g.Qs v h).x.q ∧
      (g.Qs v h).D.ψ ((cpt (g.Qs v h).w t).val a a * ((cpt (g.Qs v h).w t).val b b)⁻¹ * y) ≠ 1) →
  ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 → (g.Z (2 * n + 1)).ψl w ((cpt w t).val a a * ((cpt w t).val b b)⁻¹ * y) = 1) ∧
    ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧ (g.Z (2 * n + 1)).ψl w ((cpt w t).val a a * ((cpt w t).val b b)⁻¹ * y) ≠ 1

def CharacterNormalisationInert : Prop := AdelicConjugationCompatible → ConjugationOnAdelicComponents → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (n : ℕ)
  (v : (places k).V) (h : ¬ (places k).split v) (t : RamanujanSelberg.G k (2 * n + 1)),
  (∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : (g.Qi v h).x.K, ‖y‖ ≤ 1 → (g.Qi v h).Dx.ψ ((cpt (g.Qi v h).w t).val a a * ((cpt (g.Qi v h).w t).val b b)⁻¹ * y) = 1) ∧
    ∃ y : (g.Qi v h).x.K, ‖y‖ ≤ (g.Qi v h).x.q ∧
      (g.Qi v h).Dx.ψ ((cpt (g.Qi v h).w t).val a a * ((cpt (g.Qi v h).w t).val b b)⁻¹ * y) ≠ 1) →
  ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
    (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 → (g.Z (2 * n + 1)).ψl w ((cpt w t).val a a * ((cpt w t).val b b)⁻¹ * y) = 1) ∧
    ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧ (g.Z (2 * n + 1)).ψl w ((cpt w t).val a a * ((cpt w t).val b b)⁻¹ * y) ≠ 1

def LocalOutsideSplitNormalisedClaim : Prop := LocalOutsideSplitNormalised
def LocalOutsideInertNormalisedClaim : Prop := LocalOutsideInertNormalised
def CharacterNormalisationOfConjugation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → CharacterNormalisationSplit ∧ CharacterNormalisationInert
def SystemOfNormalisingTranslation : Prop := LocalOutsideSplitNormalised → LocalOutsideInertNormalised → CharacterNormalisationSplit → CharacterNormalisationInert → ComplexPlaceCharacterProperties → PsiUnrP → ConjugationOnAdelicComponents → AdelicBoundsOfSplitLocalBounds → AdelicOfLocalInertOutsideS → ComparisonOutsideSplitCentral →
  LocTestSdP2 → DeepS4 → LocalTestFunctionFinitePlaces → MemberLocalComponents → GFactP → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod →
  ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeLemmaOfInputs.EllPar →
  ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 →
  ArtinGalois.AsaiFamilyMasses.AsaiContinuation → ArtinGalois.AutomorphicHeckeAnalysis.L12.SysEx5
end ArtinGalois.AutomorphicHeckeAnalysis.Sx
