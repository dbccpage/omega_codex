import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def IsUniformSplitFamily {G : Glob F k} {Q : QS G} {m : ℕ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (E : SplitWhittakerFamily Q m Φ) : Prop :=
  (GaugeW Q.D E.W₁ ∧ GaugeW Q.D E.W₂) ∨ Subsingleton E.Ω
def SplitDualZetaIntegral {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r : ℕ) (W : x.G n → x.G n → ℂ) (W₁ W₂ : x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ D fun a₁ : x.G r => LocalCorrespondence.iwasawaIntegral₂ D fun a₂ : x.G r =>
    LocalCorrespondence.ev (fun g₁ => LocalCorrespondence.ev (fun g₂ => W g₁ g₂) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₂.val)) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₁.val) * W₁ a₁ * W₂ a₂ *
      ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s + ((n : ℂ) - r - 1) / 2)
def splitWhittakerAverage {x : LocalCorrespondence.LF} (D Dm : LocalCorrespondence.Ms x) (n r' L : ℕ) (lv : ℕ → ℕ) (W : x.G n → x.G n → ℂ) (g₁ g₂ : x.G n) : ℂ :=
  iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L (fun h₁ => iteratedColumnAverage Dm n (r' + 1) lv (twistedColumnAverage Dm n r' L (fun h₂ => W h₁ h₂)) g₂)) g₁

def SplitZetaMeanExchange : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), 2 * (r' + 1) < n →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ → ∀ (V₁ V₂ : Ω → x.G n → ℂ) (f : Ω → ℂ),
  Measurable f → (∃ B : ℝ, ∀ o, ‖f o‖ ≤ B) → GaugeW D V₁ → GaugeW D V₂ → LevelW V₁ → LevelW V₂ →
  (∀ g₁ g₂, Measurable fun o => V₁ o g₁ * V₂ o g₂) →
  ∀ W₁ W₂ : x.G (r' + 1) → ℂ, GaugeW D (fun _ : Unit => W₁) → LevelW (fun _ : Unit => W₁) →
    GaugeW D (fun _ : Unit => W₂) → LevelW (fun _ : Unit => W₂) →
  ∃ C₀ : ℝ, ∀ s : ℂ, s.re < C₀ →
    (∀ o, DifferentiableAt ℂ (DualZetaIntegral D n (r' + 1) (V₁ o) W₁) s ∧ DifferentiableAt ℂ (DualZetaIntegral D n (r' + 1) (V₂ o) W₂) s) ∧
    SplitDualZetaIntegral D n (r' + 1) (fun g₁ g₂ => ∫ o, f o * V₁ o g₁ * V₂ o g₂ ∂μ) W₁ W₂ s =
      ∫ o, f o * (DualZetaIntegral D n (r' + 1) (V₁ o) W₁ s * DualZetaIntegral D n (r' + 1) (V₂ o) W₂ s) ∂μ
def GammaIndependentOfMeasureDatum : Prop := ∀ (x : LocalCorrespondence.LF) (D D' : LocalCorrespondence.Ms x), D'.ψ = D.ψ → D'.dx = D.dx →
  ∀ (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (s : ℂ), rankinSelbergGamma D' σ τ s = rankinSelbergGamma D σ τ s
def SplitMeanCommutesAverage : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), GaugeW Q.D E.W₁ → GaugeW Q.D E.W₂ →
  ∀ (L : ℕ) (lv : ℕ → ℕ) (g₁ g₂ : Q.x.G (m + 1)),
    splitWhittakerAverage Q.D Q.Dm (m + 1) r' L lv (Q.SplitWhittakerOfTestFunction Φ) g₁ g₂ =
      ∫ o, E.f o * iteratedColumnAverage Q.D (m + 1) (r' + 1) lv (twistedColumnAverage Q.D (m + 1) r' L (E.W₁ o)) g₁ *
        iteratedColumnAverage Q.Dm (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dm (m + 1) r' L (E.W₂ o)) g₂ ∂E.μ
def SplitWhittakerOfAverage : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ (L : ℕ) (lv : ℕ → ℕ) (g₁ g₂ : Q.x.G (m + 1)),
  Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ)) g₁ g₂ = splitWhittakerAverage Q.D Q.Dm (m + 1) r' L lv (Q.SplitWhittakerOfTestFunction Φ) g₁ g₂

def SplitUniformMeanIdentity : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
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
      ∃ L₀ : ℕ, ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → L + L₀ ≤ lv 0 → (∀ i, lv i + L₀ ≤ lv (i + 1)) →
        ∃ C : ℝ, ∀ s : ℂ, s.re < C →
          Q.SplitDualZetaIntegral₂ (m + 1) (r' + 1) (Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ))) W₁ W₂ s =
            ∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ

def InertLocalIdentityUniform (G : Glob F k) (m r' : ℕ) : Prop :=
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : Fam Q m Φ), Q.Test ω Φ → IsUniformInertFamily E →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ pa pb : Polynomial ℂ, GamFlat G Q σ' pa pb →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁) →
      (∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧ (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧
        p.val = Q.ul (m + 1) p'.val) → E.W o (g * p) = E.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s) →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W' →
      ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
          hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
            Q.inertProportionalityFactor c j lam ωP s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def SplitLocalIdentityUniform (G : Glob F k) (m r' : ℕ) : Prop :=
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), Q.Test ω Φ → IsUniformSplitFamily E →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) →
    ∀ pa pb : Polynomial ℂ, GamFlatS G Q σ₁ σ₂ pa pb →
      (∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
          E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
          ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)) →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ → SpecialD Q.D V W₂ →
      ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) *
            rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
            Q.splitProportionalityFactor c ω₁ ω₂ s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def SplitZetaMeanExchangeClaim : Prop := SplitZetaMeanExchange
def GammaIndependenceClaim : Prop := GammaIndependentOfMeasureDatum
def SplitMeanAverageOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  UniformGaugeCompactTranslate → SplitMeanCommutesAverage (F := F) (k := k)
def SplitWhittakerOfAverageAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  SplitWhittakerOfAverage (F := F) (k := k)
def SplitUniformMeanOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  FacSt → LocalCorrespondence.LocalDataNonempty → WGauge1St → UniformGaugeCompactTranslate → X4avgSt → SplitZetaMeanExchange → X4gamSt → X4contSt → X4genSt → GammaIndependentOfMeasureDatum →
  SplitMeanCommutesAverage (F := F) (k := k) → SplitWhittakerOfAverage (F := F) (k := k) → SplitUniformMeanIdentity (F := F) (k := k)
def UniformLocalIdentityOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertRootExchangeUnfolding (F := F) (k := k) → InertFoldingCoprime (F := F) (k := k) → InertUniformMeanIdentity (F := F) (k := k) →
  SplitRootExchangeUnfolding (F := F) (k := k) → SplitFoldingCoprime (F := F) (k := k) → SplitUniformMeanIdentity (F := F) (k := k) →
  TestAvgISt (F := F) (k := k) → TestAvgSSt (F := F) (k := k) →
  ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 → InertLocalIdentityUniform G m r' ∧ SplitLocalIdentityUniform G m r'
end ArtinGalois.EllipticWhittakerLocal
