import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitMean
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def X4iter2St : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), 2 * (r' + 1) < n → ∀ V₀ ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∃ L₀ : ℕ,
  ∀ (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ, (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) →
  ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → 2 * L + L₀ ≤ lv 0 → (∀ i, lv i + L + L₀ ≤ lv (i + 1)) → ∀ a : x.G (r' + 1),
    WhittakerUnipotentIntegral D n (r' + 1) (n - 1) (fun g => LocalCorrespondence.ev (iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L W)) (g.val * upperLeftBlockEmbed n a.val)) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ (-((n : ℂ) - (r' + 1) - 1)) *
        WhittakerUnipotentIntegral D n (r' + 1) (r' + 1) (fun g => LocalCorrespondence.ev (twistedColumnAverage D n r' L W) (g.val * upperLeftBlockEmbed n a.val))
def X4gam2St : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), Odd n → 2 * (r' + 1) < n → IsCompactMeasureNormalized D →
  ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
  ∀ (σ' : LocalCorrespondence.Irr x (r' + 1)), σ'.Generic → ∀ W' ∈ σ'.Wh D.ψ⁻¹, SpecialD D V W' → ∀ V₀ ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∃ L₀ : ℕ,
  ∀ (σ : LocalCorrespondence.Irr x n), σ.Generic → (∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ σ' P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε) →
  ∀ W ∈ σ.Wh D.ψ, W 1 = 1 → (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) →
  (∀ (g p : x.G n), (∃ p' : x.G (r' + 1), p'.val ∈ V ∧
      (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = upperLeftBlockEmbed n p'.val) → W (g * p) = W g) →
  ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → 2 * L + L₀ ≤ lv 0 → (∀ i, lv i + L + L₀ ≤ lv (i + 1)) →
  ∃ C : ℝ, ∀ s : ℂ, s.re < C →
    DualZetaIntegral D n (r' + 1) (iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L W)) W' s = rankinSelbergGamma D σ σ' (1 / 2 + s)
def InertMeanIdentityLatticeLevels : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy →
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : Fam Q m Φ), Q.Test ω Φ → IsUniformInertFamily E →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic → HasExponentsBelowHalf σ' →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
    (∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧ (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧
        p.val = Q.ul (m + 1) p'.val) → E.W o (g * p) = E.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s) →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W' →
      ∃ L₀ : ℕ, ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → 2 * L + L₀ ≤ lv 0 → (∀ i, lv i + L + L₀ ≤ lv (i + 1)) →
        ∃ C : ℝ, ∀ s : ℂ, s.re < C →
        Q.InertDualZetaIntegral (m + 1) (r' + 1) (Q.InertWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv
            (fun s' => ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
              (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) * Φ (Q.act s' (Q.nUp (m + 1) (r' + 1) (r' + 1) z))
              ∂Measure.pi fun _ => Q.Dx.dx))) W' s =
          ∫ o, E.f o * rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ

def SplitMeanIdentityLatticeLevels : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), Q.Test ω Φ → IsUniformSplitFamily E →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
    (∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
      (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
      (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
      (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
        E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
        ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)) →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ → SpecialD Q.D V W₂ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → 2 * L + L₀ ≤ lv 0 → (∀ i, lv i + L + L₀ ≤ lv (i + 1)) →
        ∃ C : ℝ, ∀ s : ℂ, s.re < C →
          Q.SplitDualZetaIntegral₂ (m + 1) (r' + 1) (Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ))) W₁ W₂ s =
            ∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ

def X4iter2 : Prop := WhittakerOrbitalStep → WhittakerAverageMemModel → X4iter2St
def X4gam2 : Prop := RankinSelbergFunctionalEquationOddRank → WhittakerAverageMemModel → X4iter2St → X4oneSt → X4gam2St
def InertLatticeMeanOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  FacSt → LocalCorrespondence.LocalDataNonempty → WGauge1St → UniformGaugeCompactTranslate → X4avgSt → ZetaMeanExchange → X4gam2St → X4contSt → X4genSt →
  X4meanSt (F := F) (k := k) → InertWhittakerOfAverage (F := F) (k := k) → InertMeanIdentityLatticeLevels (F := F) (k := k)
def SplitLatticeMeanOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  FacSt → LocalCorrespondence.LocalDataNonempty → WGauge1St → UniformGaugeCompactTranslate → X4avgSt → SplitZetaMeanExchange → X4gam2St → X4contSt → X4genSt → GammaIndependentOfMeasureDatum →
  SplitMeanCommutesAverage (F := F) (k := k) → SplitWhittakerOfAverage (F := F) (k := k) → SplitMeanIdentityLatticeLevels (F := F) (k := k)
def LocalIdentityOfLatticeMeans : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertRootExchangeUnfolding (F := F) (k := k) → InertFoldingCoprime (F := F) (k := k) → InertMeanIdentityLatticeLevels (F := F) (k := k) →
  SplitRootExchangeUnfolding (F := F) (k := k) → SplitFoldingCoprime (F := F) (k := k) → SplitMeanIdentityLatticeLevels (F := F) (k := k) →
  TestAvgISt (F := F) (k := k) → TestAvgSSt (F := F) (k := k) →
  ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 → InertLocalIdentityUniform G m r' ∧ SplitLocalIdentityUniform G m r'
end ArtinGalois.EllipticWhittakerLocal
