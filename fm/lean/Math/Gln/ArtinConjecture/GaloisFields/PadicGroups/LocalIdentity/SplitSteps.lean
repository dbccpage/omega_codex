import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitSlices
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QS
variable {G : Glob F k} (Q : QS G)
def nUp (n r c : ℕ) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0
def colInt (n r c l : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s =>
  ∫ z in {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l},
    Φ ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
def natPhi (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  (List.range (n - r - 1)).foldl (fun Ψ i => Q.colInt n r (r + 1 + i) (lv i) Ψ) Φ
def latAvg (n r' L : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s =>
  ∫ z in {z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ L ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ L},
    (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) *
      Φ ((Q.nUp n (r' + 1) (r' + 1) z.1)⁻¹ * s * Q.nUp n (r' + 1) (r' + 1) z.2)
    ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
def sX (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : r ≤ i.val ∧ j.val < r then 2 * Q.dv * Q.e.f (X ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0
def lrU (n r : ℕ) (b : QL.Tri (n - r) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then
    b ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega⟩ else 0
def SplitPartialOrbitalIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (xr : Fin r → Q.y.K) : ℂ :=
  ((‖a₁.det‖ * ‖a₂.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
  ∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K),
    Φ ((Q.lrU n r p.2 * upperLeftBlockEmbed n a₁)⁻¹ * Q.sX n r (fun i => if h : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else xr) *
      upperLeftBlockEmbed n a₂) *
    conj ((Q.D.ψ (∑ q : QL.Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure))
def SplitUnfoldedZetaIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r => ∫ b : QL.Tri r → Q.x.K,
    LocalCorrespondence.ev (fun c₁ : Q.x.G r => Q.SplitPartialOrbitalIntegral n r Φ c₁.val a₂.val (fun i => if i.val + 1 = r then 1 else 0) * W₁ c₁ * W₂ a₂ *
        ((‖c₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ s) (Q.uT b * a₁.val) ∂Measure.pi fun _ => Q.splitQuotientMeasure
def SplitDualZetaIntegral₂ (n r : ℕ) (W : Q.x.G n → Q.x.G n → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r =>
    LocalCorrespondence.ev (fun g₁ => LocalCorrespondence.ev (fun g₂ => W g₁ g₂) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₂.val)) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₁.val) * W₁ a₁ * W₂ a₂ *
      ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s + ((n : ℂ) - r - 1) / 2)
end QS

open QS

def SplitLocalIdentityPerPlace (G : Glob F k) (m r' : ℕ) : Prop :=
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) →
    ∀ pa pb : Polynomial ℂ, GamFlatS G Q σ₁ σ₂ pa pb →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ → SpecialD Q.D V W₂ →
      ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) *
            rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
            Q.splitProportionalityFactor c ω₁ ω₂ s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def SplitRootExchangeUnfolding : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr →
    IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ → SpecialD Q.D V W₂ →
      ∃ L₀ : ℕ, ∀ lv : ℕ → ℕ → ℕ, (∀ L, L + L₀ ≤ lv L 0 ∧ ∀ i, lv L i + L₀ ≤ lv L (i + 1)) → ∀ s : ℂ, M₀ ≤ s.re →
        ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
          Tendsto (fun L : ℕ => Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) (lv L) (Q.latAvg (m + 1) r' L Φ)) W₁ W₂ s)
            atTop (𝓝 (J / Q.splitProportionalityFactor c ω₁ ω₂ s))

def SplitFoldingGammaIdentity : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ (c : Fin 3 → kˣ) (C' : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ pa pb : Polynomial ℂ, GamFlatS G Q σ₁ σ₂ pa pb → ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ,
      ∃ (A B : Polynomial ℂ) (d : ℕ), B ≠ 0 ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C →
          Q.SplitDualZetaIntegral₂ (m + 1) (r' + 1) (Q.SplitWhittakerOfTestFunction Φ) W₁ W₂ s * B.eval ((Q.x.q : ℂ) ^ (-s)) * ((Q.x.q : ℂ) ^ (-s)) ^ d =
            A.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, C' < s.re →
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) Φ W₁ W₂ s * B.eval ((Q.x.q : ℂ) ^ (-s)) *
              ((Q.x.q : ℂ) ^ (-s)) ^ d =
            Q.splitProportionalityFactor c ω₁ ω₂ s * A.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def SplitGammaMeanFormula : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
    (∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
      (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
      (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
      (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
        E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
        ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)) →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ → SpecialD Q.D V W₂ →
      ∃ (L₀ : ℕ) (C : ℝ), ∀ (L : ℕ) (lv : ℕ → ℕ), L₀ ≤ L → L + L₀ ≤ lv 0 → (∀ i, lv i + L₀ ≤ lv (i + 1)) →
        ∀ s : ℂ, s.re < C →
          Q.SplitDualZetaIntegral₂ (m + 1) (r' + 1) (Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ))) W₁ W₂ s =
            ∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ

def SplitRootExchangeAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WhittakerOrbitalStep → SplitRootExchangeUnfolding (F := F) (k := k)
def SplitFoldingGammaAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitFoldingGammaIdentity (F := F) (k := k)
def SplitIdentityOfFunctionalEquation : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  RankinSelbergFunctionalEquationOddRank → WhittakerFunctionalUnique → WhittakerOrbitalStep → FacSt → LocalCorrespondence.LocalDataNonempty → SplitGammaMeanFormula (F := F) (k := k)
def LocalIdentityAllPlaces : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertRootExchangeUnfolding (F := F) (k := k) → InertWhittakerPointwiseFormula (F := F) (k := k) → InertFoldingGammaIdentity (F := F) (k := k) → InertGammaMeanFormula (F := F) (k := k) →
  SplitRootExchangeUnfolding (F := F) (k := k) → SplitFoldingGammaIdentity (F := F) (k := k) → SplitGammaMeanFormula (F := F) (k := k) → KirillovContainsFiniteDoubleCosetSupport → AvgSt → KirillovInjectivityLocal →
  ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 → InertLocalIdentityPerPlace G m r' ∧ SplitLocalIdentityPerPlace G m r'
end ArtinGalois.EllipticWhittakerLocal
