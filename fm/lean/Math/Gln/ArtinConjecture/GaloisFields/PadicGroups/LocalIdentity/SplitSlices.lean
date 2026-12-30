import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def blockSwapMatrix {K : Type} [Field K] (n r : ℕ) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
  if i.val < r then (if j.val = i.val + (n - r) then 1 else 0)
  else if n - r ≤ i.val then (if i.val = j.val + (n - r) then 1 else 0)
  else if i = j then 1 else 0
def mirabolicElement {K : Type} [Field K] {r' : ℕ} (h : Matrix (Fin r') (Fin r') K) (c : Fin r' → K) :
    Matrix (Fin (r' + 1)) (Fin (r' + 1)) K := Matrix.of fun i j =>
  if hi : i.val < r' then (if hj : j.val < r' then h ⟨i, hi⟩ ⟨j, hj⟩ else c ⟨i, hi⟩) else if i = j then 1 else 0

def QL.uT0 {K : Type} [Field K] {n : ℕ} (b : QL.Tri n → K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0

namespace QS
variable {G : Glob F k} (Q : QS G) {n : ℕ}
def splitLocalYElement (n r : ℕ) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Matrix.of fun i j =>
  if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ n - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < n - r then bM ⟨(i, j), h.1, h'.1, h'.2⟩ else bF ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
  else 0
def splitSuperdiagonalCharacter (u : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  (Q.D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u i j else 0) : ℂ)
def SplitSliceIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r) : ℂ :=
  ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
  ∫ b : ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K),
    Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r b.1.1 b.1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 b.2)) *
      conj (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r b.1.1 b.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 b.2)
    ∂(((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (Measure.pi fun _ => Q.D.dx))
def slice (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => ∫ b₁ : QL.Tri r → Q.x.K, LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r => ∫ b₂ : QL.Tri r → Q.x.K,
    LocalCorrespondence.ev (fun c₁ : Q.x.G r => LocalCorrespondence.ev (fun c₂ : Q.x.G r =>
      if ‖c₁.val.det‖ * ‖c₂.val.det‖ = (Q.x.q : ℝ) ^ t then
        Q.SplitSliceIntegral n r Φ c₁ c₂ * W₁ c₁ * W₂ c₂ * ((‖c₁.val.det‖ * ‖c₂.val.det‖ : ℝ) : ℂ) ^ s else 0) (Q.uT b₂ * a₂.val))
      (Q.uT b₁ * a₁.val) ∂Measure.pi fun _ => Q.D.dx ∂Measure.pi fun _ => Q.D.dx
def Special {r' : ℕ} (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)) (W : Q.x.G (r' + 1) → ℂ) : Prop :=
  (∀ (h : Q.x.G r') (c : Fin r' → Q.x.K), LocalCorrespondence.ev W (mirabolicElement h.val c) ≠ 0 →
    ∃ (u : Q.x.G (r' + 1)) (p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧
      p ∈ V ∧ mirabolicElement h.val c = u.val * p) ∧
  (∀ (h : Q.x.G r') (c : Fin r' → Q.x.K), mirabolicElement h.val c ∈ V → LocalCorrespondence.ev W (mirabolicElement h.val c) = W 1) ∧
  W 1 ≠ 0 ∧ kirD Q.D W W = conj (W 1)
def splitProportionalityFactor (c : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) : ℂ :=
  let av : k → ℝ := fun a => ‖algebraMap k Q.x.K a‖ * ‖algebraMap k Q.x.K (G.c.σ a)‖
  ((av (c 0) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((av (c 1) : ℝ) : ℂ) ^ s *
    (ω₁ (Units.map (algebraMap k Q.x.K).toMonoidHom (c 2)) : ℂ) *
    (ω₂ (Units.map ((algebraMap k Q.x.K).comp G.c.σ.toRingHom).toMonoidHom (c 2)) : ℂ)
end QS

namespace QS
variable {G : Glob F k} (Q : QS G)
def flickerIntegral {r' : ℕ} (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ) (z : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h : Q.y.G (r' + 1) => LocalCorrespondence.ev W₁ (Q.up h).val * LocalCorrespondence.ev W₂ (Q.up h).val * Fs (h.val (Fin.last r')) *
    ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ z
def dualFlickerIntegral {r' : ℕ} (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ) (z : ℂ) : ℂ :=
  Q.flickerIntegral (LocalCorrespondence.tilde W₁) (LocalCorrespondence.tilde W₂) (LocalCorrespondence.hat Q.Dy Fs) z
end QS

def GamFlatS (G : Glob F k) (Q : QS G) {r' : ℕ} (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (pa pb : Polynomial ℂ) : Prop :=
  pb ≠ 0 ∧ ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ Fs : (Fin (r' + 1) → Q.y.K) → ℂ, IsLocallyConstant Fs →
    HasCompactSupport Fs → ∃ ra rb rda rdb : Polynomial ℂ, rb ≠ 0 ∧ rdb ≠ 0 ∧
      (∃ c : ℝ, ∀ z : ℂ, c < z.re → Q.flickerIntegral W₁ W₂ Fs z * rb.eval ((Q.y.q : ℂ) ^ (-z)) = ra.eval ((Q.y.q : ℂ) ^ (-z))) ∧
      (∃ c : ℝ, ∀ z : ℂ, c < z.re → Q.dualFlickerIntegral W₁ W₂ Fs z * rdb.eval ((Q.y.q : ℂ) ^ (-z)) = rda.eval ((Q.y.q : ℂ) ^ (-z))) ∧
      ∀ z : ℂ, rda.eval ((Q.y.q : ℂ) ^ (-(1 - z))) * rb.eval ((Q.y.q : ℂ) ^ (-z)) * pb.eval ((Q.y.q : ℂ) ^ (-z)) =
        pa.eval ((Q.y.q : ℂ) ^ (-z)) * ra.eval ((Q.y.q : ℂ) ^ (-z)) * rdb.eval ((Q.y.q : ℂ) ^ (-(1 - z)))
def SplitFlickerGammaFactorExists : Prop := ∀ (G : Glob F k) (Q : QS G) (r' : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic →
  ∃ pa pb : Polynomial ℂ, GamFlatS G Q σ₁ σ₂ pa pb

structure SplitWhittakerFamily {G : Glob F k} (Q : QS G) (m : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [cpt : CompactSpace Ω]
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  τ₁ : Ω → LocalCorrespondence.Irr Q.x (m + 1)
  τ₂ : Ω → LocalCorrespondence.Irr Q.x (m + 1)
  temp : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ o,
    (r Q.x (m + 1) (τ₁ o)).IsTemperedParameter ∧ (r Q.x (m + 1) (τ₂ o)).IsTemperedParameter
  W₁ : Ω → Q.x.G (m + 1) → ℂ
  W₂ : Ω → Q.x.G (m + 1) → ℂ
  wh : ∀ o, W₁ o ∈ (τ₁ o).Wh Q.D.ψ ∧ W₂ o ∈ (τ₂ o).Wh Q.D.ψ⁻¹
  one : ∀ o, W₁ o 1 = 1 ∧ W₂ o 1 = 1
  level : ∃ V ∈ 𝓝 (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), ∀ o (g h : Q.x.G (m + 1)), h.val ∈ V →
    W₁ o (g * h) = W₁ o g ∧ W₂ o (g * h) = W₂ o g ∧ ∀ s, Φ (h.val⁻¹ * s) = Φ s ∧ Φ (s * h.val) = Φ s
  meas : ∀ g₁ g₂, Measurable (fun o => W₁ o g₁ * W₂ o g₂)
  f : Ω → ℂ
  fb : ∃ C, ∀ o, ‖f o‖ ≤ C
  integ : ∀ g₁ g₂, Integrable (fun o => f o * W₁ o g₁ * W₂ o g₂) μ
  mean : ∀ g₁ g₂, Q.SplitWhittakerOfTestFunction Φ g₁ g₂ = ∫ o, f o * W₁ o g₁ * W₂ o g₂ ∂μ
  gmeas : ∀ (r : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x r) (s : ℂ),
    Measurable (fun o => rankinSelbergGamma Q.D (τ₁ o) σ₁ s * rankinSelbergGamma Q.Dm (τ₂ o) σ₂ s)
attribute [instance] SplitWhittakerFamily.top SplitWhittakerFamily.cpt SplitWhittakerFamily.ms

def SplitLocalIdentity (G : Glob F k) (m r' : ℕ) (c : Fin 3 → kˣ) (M₀ : ℝ) : Prop :=
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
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

def LocalIdentityAllFinitePlaces : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ), InertLocalIdentity G m r' c j M₀ ∧ SplitLocalIdentity G m r' c M₀

def SplitUnramifiedWhittakerClaim : Prop := SplitUnramifiedWhittakerValue (F := F) (k := k)
def LocalIdentityOfGammaFactors : Prop := WhittakerFunctionalUnique → RankinSelbergFunctionalEquationOddRank → FlickerGammaFactorExists (F := F) (k := k) → SplitFlickerGammaFactorExists (F := F) (k := k) → WhittakerOrbitalStep →
  LocalIdentityAllFinitePlaces (F := F) (k := k)
def L5S : Prop := SplitFlickerGammaFactorExists (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
