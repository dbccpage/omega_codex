import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Section
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeLevels
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QS
variable {G : Glob F k} (Q : QS G)
def splitUnipotentSection (n r : ℕ) (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (z : Fin r × Fin (n - r - 1) → Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else
  if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then
    (if h2 : j.val - r < n - 2 * r then
      bA ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩
    else bB ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩)
  else if h : i.val < r ∧ r + 1 ≤ j.val then z (⟨i.val, h.1⟩, ⟨j.val - r - 1, by omega⟩) else 0
def splitOrbitalSuperdiagonalCharacter {n : ℕ} (u : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  (Q.D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u i j else 0) : ℂ)
def eRS (n r : ℕ) : Fin (n - r) → Fin r → Q.y.K := fun i c => if i.val = n - 2 * r + c.val then 1 else 0
def eLastS (r : ℕ) : Fin r → Q.y.K := fun i => if i.val + 1 = r then 1 else 0
def OrS (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ p : (QL.TA n r → Q.x.K) × (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))),
    Φ ((Q.splitUnipotentSection n r p.1 p.2.1.1 p.2.1.2 * upperLeftBlockEmbed n a₁)⁻¹ * Q.sX n r (Q.eRS n r) * (Q.splitUnipotentSection n r 0 p.2.2.1 p.2.2.2 * upperLeftBlockEmbed n a₂)) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r p.1 p.2.1.1 p.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r 0 p.2.2.1 p.2.2.2)
    ∂((Measure.pi fun _ => Q.splitQuotientMeasure).prod
      (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
        ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))))
def SplitOrbitalZetaIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r =>
    Q.OrS n r Φ a₁.val a₂.val * W₁ a₁ * W₂ a₂ * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - r - 1) / 2)
def twoSidedTranslate {n : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) Q.x.K) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s => Φ (g₁⁻¹ * s * g₂)
end QS

def SplitOrbitalIteration : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ (c : kˣ) (L₀ : ℕ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (lev : ℕ), Q.Test ω Φ →
    (∀ (s g₁ g₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖g₁ i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ))) → (∀ i j, ‖g₂ i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ))) →
      Φ (g₁⁻¹ * s * g₂) = Φ s) →
    ∀ lv : ℕ → ℕ, lev + L₀ ≤ lv 0 → (∀ i, lv i + lev + L₀ ≤ lv (i + 1)) → ∀ g₁ g₂ : Q.x.G (r' + 1),
      Q.OrS (m + 1) (r' + 1) Φ g₁.val g₂.val =
        ((‖algebraMap k Q.x.K c‖ * ‖algebraMap k Q.x.K (G.c.σ c)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ (((m + 1 : ℂ) - (r' + 1) - 1) / 2) *
        ∫ b : QL.Tri (r' + 1) → Q.x.K,
          Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) lv Φ) (Q.uT b * g₁.val) g₂.val (Q.eLastS (r' + 1)) *
            conj (Q.splitUnipotentCharacter b) ∂Measure.pi fun _ => Q.splitQuotientMeasure

def SplitZetaUnfolding : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ s : ℂ, M₀ ≤ s.re →
      ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
        Integrable (fun z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) =>
          Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) W₁ W₂ s * (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ)) ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) ∧
        J = Q.splitProportionalityFactor c ω₁ ω₂ s * ∫ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) W₁ W₂ s * (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

def SplitLatticeAverageFubini : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ M₀ : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ (L : ℕ) (s : ℂ), M₀ ≤ s.re →
      Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.latAvg (m + 1) r' L Φ) W₁ W₂ s =
        ∫ z in {z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ L ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ L}, Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) W₁ W₂ s * (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

def SplitOrbitalUnfoldingLatticeGrowth : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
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
      ∃ L₀ : ℕ, ∀ lv : ℕ → ℕ → ℕ, (∀ L, 2 * L + L₀ ≤ lv L 0 ∧ ∀ i, lv L i + 2 * L + L₀ ≤ lv L (i + 1)) → ∀ s : ℂ, M₀ ≤ s.re →
        ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
          Tendsto (fun L : ℕ => Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) (lv L) (Q.latAvg (m + 1) r' L Φ)) W₁ W₂ s)
            atTop (𝓝 (J / Q.splitProportionalityFactor c ω₁ ω₂ s))

def SplitOrbitalIterationAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalIteration (F := F) (k := k)
def SplitZetaUnfoldingOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], WGaugeUSt → SplitZetaUnfolding (F := F) (k := k)
def SplitLatticeFubiniOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], WGaugeUSt → SplitLatticeAverageFubini (F := F) (k := k)
def SplitOrbitalUnfoldingOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalIteration (F := F) (k := k) → SplitZetaUnfolding (F := F) (k := k) → SplitLatticeAverageFubini (F := F) (k := k) →
  SplitOrbitalUnfoldingLatticeGrowth (F := F) (k := k)
def LocalIdentityOfLatticeGrowth : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalUnfoldingLatticeGrowth (F := F) (k := k) → InertFoldingCoprime (F := F) (k := k) → InertMeanIdentityLatticeLevels (F := F) (k := k) →
  SplitOrbitalUnfoldingLatticeGrowth (F := F) (k := k) → SplitFoldingCoprime (F := F) (k := k) → SplitMeanIdentityLatticeLevels (F := F) (k := k) →
  TestAvgISt (F := F) (k := k) → TestAvgSSt (F := F) (k := k) →
  ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 → InertLocalIdentityUniform G m r' ∧ SplitLocalIdentityUniform G m r'
end ArtinGalois.EllipticWhittakerLocal
