import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeAverages
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def GaugeW {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} {Ω : Type} (W : Ω → x.G n → ℂ) : Prop :=
  ∃ (c : ℕ) (C A : ℝ), 1 ≤ A ∧ ∀ (o : Ω) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n),
    (LocalCorrespondence.ev (W o) (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val) ≠ 0 →
      ∀ i j : Fin n, j.val = i.val + 1 → μ j - c ≤ μ i) ∧
    ‖LocalCorrespondence.ev (W o) (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val)‖ ≤ C * A ^ ∑ i, (μ i).natAbs
def LeftPsi {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) {n : ℕ} {Ω : Type} (W : Ω → x.G n → ℂ) : Prop :=
  ∀ (o : Ω) (u g : x.G n), u.val.BlockTriangular id → (∀ i, u.val i i = 1) →
    W o (u * g) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * W o g
def LevelW {x : LocalCorrespondence.LF} {n : ℕ} {Ω : Type} (W : Ω → x.G n → ℂ) : Prop :=
  ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∀ (o : Ω) (g h : x.G n), h.val ∈ V → W o (g * h) = W o g
def IsUniformInertFamily {G : Glob F k} {Q : QL G} {m : ℕ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (E : Fam Q m Φ) : Prop :=
  GaugeW Q.Dx E.W ∨ Subsingleton E.Ω

def columnAverage {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r c l : ℕ) (W : x.G n → ℂ) (g : x.G n) : ℂ :=
  ∫ z in {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ (x.q : ℝ) ^ l}, LocalCorrespondence.ev W (g.val * upperUnipotentColumn n r c z) ∂Measure.pi fun _ => D.dx
def iteratedColumnAverage {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r : ℕ) (lv : ℕ → ℕ) (W : x.G n → ℂ) : x.G n → ℂ :=
  (List.range (n - r - 1)).foldl (fun Ψ i => columnAverage D n r (r + 1 + i) (lv i) Ψ) W
def twistedColumnAverage {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r' L : ℕ) (W : x.G n → ℂ) (g : x.G n) : ℂ :=
  ∫ z in {z : Fin (r' + 1) → x.K | ∀ i, ‖z i‖ ≤ (x.q : ℝ) ^ L},
    (D.ψ (-(z (Fin.last r'))) : ℂ) * LocalCorrespondence.ev W (g.val * upperUnipotentColumn n (r' + 1) (r' + 1) z) ∂Measure.pi fun _ => D.dx
def DualZetaIntegral {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r : ℕ) (W : x.G n → ℂ) (W' : x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ D fun a : x.G r => LocalCorrespondence.ev W (blockShiftPermMatrix n r * upperLeftBlockEmbed n a.val) * W' a * absDetCpow a (s + ((n : ℂ) - r - 1) / 2)

def UniformGaugeCompactTranslate : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (Ω : Type) (W : Ω → x.G n → ℂ), GaugeW D W → LeftPsi D.ψ W →
  ∀ H : Set (x.G n), IsCompact ((fun h : x.G n => h.val) '' H) → IsCompact ((fun h : x.G n => (h⁻¹).val) '' H) →
    GaugeW D (fun p : Ω × H => fun g => W p.1 (g * p.2.1))
def X4avgSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), 2 * (r' + 1) < n → ∀ (Ω : Type) [MeasurableSpace Ω]
  (W : Ω → x.G n → ℂ), GaugeW D W → LeftPsi D.ψ W → LevelW W → (∀ g, Measurable fun o => W o g) →
  ∀ (L : ℕ) (lv : ℕ → ℕ),
    GaugeW D (fun o => iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L (W o))) ∧
    LeftPsi D.ψ (fun o => iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L (W o))) ∧
    LevelW (fun o => iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L (W o))) ∧
    ∀ g, Measurable fun o => iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L (W o)) g
def ZetaMeanExchange : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), 2 * (r' + 1) < n →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ → ∀ (W : Ω → x.G n → ℂ) (f : Ω → ℂ),
  Measurable f → (∃ B : ℝ, ∀ o, ‖f o‖ ≤ B) → GaugeW D W → LevelW W → (∀ g, Measurable fun o => W o g) →
  ∀ W' : x.G (r' + 1) → ℂ, GaugeW D (fun _ : Unit => W') → LevelW (fun _ : Unit => W') →
  ∃ C₀ : ℝ, ∀ s : ℂ, s.re < C₀ →
    (∀ o, DifferentiableAt ℂ (DualZetaIntegral D n (r' + 1) (W o) W') s) ∧
    DualZetaIntegral D n (r' + 1) (fun g => ∫ o, f o * W o g ∂μ) W' s = ∫ o, f o * DualZetaIntegral D n (r' + 1) (W o) W' s ∂μ
def WhittakerAverageMemModel : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ,
  (∀ r c l : ℕ, columnAverage D n r c l W ∈ σ.Wh D.ψ) ∧ ∀ r' L : ℕ, twistedColumnAverage D n r' L W ∈ σ.Wh D.ψ
def X4iterSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), 2 * (r' + 1) < n → ∀ V₀ ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∃ L₀ : ℕ,
  ∀ (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ, (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) →
  ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → L + L₀ ≤ lv 0 → (∀ i, lv i + L₀ ≤ lv (i + 1)) → ∀ a : x.G (r' + 1),
    WhittakerUnipotentIntegral D n (r' + 1) (n - 1) (fun g => LocalCorrespondence.ev (iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L W)) (g.val * upperLeftBlockEmbed n a.val)) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ (-((n : ℂ) - (r' + 1) - 1)) *
        WhittakerUnipotentIntegral D n (r' + 1) (r' + 1) (fun g => LocalCorrespondence.ev (twistedColumnAverage D n r' L W) (g.val * upperLeftBlockEmbed n a.val))
def X4oneSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), 2 * (r' + 1) < n → IsCompactMeasureNormalized D →
  ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
  ∀ (σ' : LocalCorrespondence.Irr x (r' + 1)), ∀ W' ∈ σ'.Wh D.ψ⁻¹, SpecialD D V W' → ∀ V₀ ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∃ L₀ : ℕ,
  ∀ (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ, W 1 = 1 → (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) →
  (∀ (g p : x.G n), (∃ p' : x.G (r' + 1), p'.val ∈ V ∧
      (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = upperLeftBlockEmbed n p'.val) → W (g * p) = W g) →
  ∀ L : ℕ, L₀ ≤ L → ∀ s : ℂ,
    LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G (r' + 1) =>
      WhittakerUnipotentIntegral D n (r' + 1) (r' + 1) (fun g => LocalCorrespondence.ev (twistedColumnAverage D n r' L W) (g.val * upperLeftBlockEmbed n a.val)) * W' a *
        absDetCpow a (s - ((n : ℂ) - (r' + 1) - 1) / 2)) = 1
def X4gamSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), Odd n → 2 * (r' + 1) < n → IsCompactMeasureNormalized D →
  ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
  ∀ (σ' : LocalCorrespondence.Irr x (r' + 1)), σ'.Generic → ∀ W' ∈ σ'.Wh D.ψ⁻¹, SpecialD D V W' → ∀ V₀ ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∃ L₀ : ℕ,
  ∀ (σ : LocalCorrespondence.Irr x n), σ.Generic → (∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ σ' P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε) →
  ∀ W ∈ σ.Wh D.ψ, W 1 = 1 → (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) →
  (∀ (g p : x.G n), (∃ p' : x.G (r' + 1), p'.val ∈ V ∧
      (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = upperLeftBlockEmbed n p'.val) → W (g * p) = W g) →
  ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → L + L₀ ≤ lv 0 → (∀ i, lv i + L₀ ≤ lv (i + 1)) →
  ∃ C : ℝ, ∀ s : ℂ, s.re < C →
    DualZetaIntegral D n (r' + 1) (iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L W)) W' s = rankinSelbergGamma D σ σ' (1 / 2 + s)
def X4poleSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x)
  (n r : ℕ) (σ : LocalCorrespondence.Irr x n) (σ' : LocalCorrespondence.Irr x r), 0 < r → r < n → (rr x n σ).IsTemperedParameter → HasExponentsBelowHalf σ' →
  ∀ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ σ' P Pd ε → IsNormalizedLocalFactors x P Pd ε → ∀ w : ℂ, 1 / 2 ≤ w.re → Pd w ≠ 0
def X4contSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x)
  (n r : ℕ) (σ : LocalCorrespondence.Irr x n) (σ' : LocalCorrespondence.Irr x r), 0 < r → r < n → (rr x n σ).IsTemperedParameter → HasExponentsBelowHalf σ' →
  ∀ (Fv : ℂ → ℂ) (C₀ C₁ : ℝ), C₀ ≤ 0 → (∀ s : ℂ, s.re < C₀ → DifferentiableAt ℂ Fv s) →
  (∀ s : ℂ, s.re < C₁ → Fv s = rankinSelbergGamma D σ σ' (1 / 2 + s)) → ∀ s : ℂ, s.re < C₀ → Fv s = rankinSelbergGamma D σ σ' (1 / 2 + s)
def X4genSt : Prop := LocalCorrespondence.LocalDataNonempty → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ, W ≠ 0 → σ.Generic
def WGauge1St : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle), Continuous ψ →
  ψ ≠ 1 → ∀ W ∈ σ.Wh ψ, GaugeW D (fun _ : Unit => W) ∧ LevelW (fun _ : Unit => W)
def X4meanSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : Fam Q m Φ), GaugeW Q.Dx E.W →
  ∀ (L : ℕ) (lv : ℕ → ℕ) (g : Q.x.G (m + 1)),
    iteratedColumnAverage Q.Dx (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dx (m + 1) r' L (Q.InertWhittakerOfTestFunction Φ)) g =
      ∫ o, E.f o * iteratedColumnAverage Q.Dx (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dx (m + 1) r' L (E.W o)) g ∂E.μ
def InertWhittakerOfAverage : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ (L : ℕ) (lv : ℕ → ℕ) (g : Q.x.G (m + 1)),
  Q.InertWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (fun s' => ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
      (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) * Φ (Q.act s' (Q.nUp (m + 1) (r' + 1) (r' + 1) z)) ∂Measure.pi fun _ => Q.Dx.dx)) g =
    iteratedColumnAverage Q.Dx (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dx (m + 1) r' L (Q.InertWhittakerOfTestFunction Φ)) g

def InertUniformMeanIdentity : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy →
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : Fam Q m Φ), Q.Test ω Φ → IsUniformInertFamily E →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic → HasExponentsBelowHalf σ' →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
    (∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧ (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧
        p.val = Q.ul (m + 1) p'.val) → E.W o (g * p) = E.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s) →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W' →
      ∃ L₀ : ℕ, ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → L + L₀ ≤ lv 0 → (∀ i, lv i + L₀ ≤ lv (i + 1)) →
        ∃ C : ℝ, ∀ s : ℂ, s.re < C →
        Q.InertDualZetaIntegral (m + 1) (r' + 1) (Q.InertWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv
            (fun s' => ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
              (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) * Φ (Q.act s' (Q.nUp (m + 1) (r' + 1) (r' + 1) z))
              ∂Measure.pi fun _ => Q.Dx.dx))) W' s =
          ∫ o, E.f o * rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ

def UniformGaugeTranslateClaim : Prop := UniformGaugeCompactTranslate
def MeanAverageOfUniformGauge : Prop := UniformGaugeCompactTranslate → X4avgSt
def ZetaMeanExchangeClaim : Prop := ZetaMeanExchange
def WhittakerAverageMemModelClaim : Prop := WhittakerAverageMemModel
def X4iter : Prop := WhittakerOrbitalStep → WhittakerAverageMemModel → X4iterSt
def X4one : Prop := X4oneSt
def MeanGammaFactorOfFunctionalEquation : Prop := RankinSelbergFunctionalEquationOddRank → WhittakerAverageMemModel → X4iterSt → X4oneSt → X4gamSt
def X4pole : Prop := X4poleSt
def X4cont : Prop := X4poleSt → X4contSt
def X4gen : Prop := X4genSt
def WhittakerGaugeClaim : Prop := WGauge1St
def X4mean : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], UniformGaugeCompactTranslate → X4meanSt (F := F) (k := k)
def InertWhittakerOfAverageAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertWhittakerOfAverage (F := F) (k := k)
def X4g : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  FacSt → LocalCorrespondence.LocalDataNonempty → WGauge1St → UniformGaugeCompactTranslate → X4avgSt → ZetaMeanExchange → X4gamSt → X4contSt → X4genSt →
  X4meanSt (F := F) (k := k) → InertWhittakerOfAverage (F := F) (k := k) → InertUniformMeanIdentity (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
