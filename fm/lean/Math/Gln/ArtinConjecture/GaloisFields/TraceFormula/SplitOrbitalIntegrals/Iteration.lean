import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Section
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Iteration
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QS
variable {G : Glob F k} (Q : QS G)
def splitBlockSectionMatrix (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if i = c then 1 else
  if h : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val then
    (if h2 : j - r ≤ i.val - r ∧ n - 2 * r + (j + r - n) ≤ c.val - r then
      yk ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2.1, h2.2⟩
    else yd ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2⟩)
  else if h : r ≤ i.val ∧ i.val < j ∧ c.val < r then X (⟨i.val - r, by omega⟩, ⟨c.val, h.2.2⟩)
  else if h : i.val < r ∧ j + 1 ≤ c.val then z (⟨i.val, h.1⟩, ⟨c.val - j - 1, by omega⟩) else 0
def shiftedIndicatorMatrix (n r j : ℕ) : Fin (n - r) → Fin r → Q.y.K := fun i c =>
  if i.val = n - 2 * r + c.val ∧ j + r - n ≤ c.val then 1 else 0
def upperLeftEmbedSplit (l r : ℕ) (M : Matrix (Fin l) (Fin l) Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K := of fun i c =>
  if h : i.val < l ∧ c.val < l then M ⟨i.val, h.1⟩ ⟨c.val, h.2⟩ else if i = c then 1 else 0
def OjS (n r j : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ U : QL.Tri (j + r - n + 1) → Q.x.K,
    (∫ p : (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))),
      Φ ((Q.splitBlockSectionMatrix n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * a₁))⁻¹ *
          Q.sX n r (Q.shiftedIndicatorMatrix n r j) * (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n a₂)) *
        conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 p.2.2.2.2)
      ∂((Measure.pi fun _ => Q.splitQuotientMeasure).prod ((Measure.pi fun _ => Q.splitQuotientMeasure).prod
        (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
          ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)))))) * conj (Q.splitUnipotentCharacter U)
    ∂Measure.pi fun _ => Q.splitQuotientMeasure
end QS

def SplitOrbitalStepOn (P : ℕ → ℕ → ℕ → Prop) : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∀ j : ℕ, r' + 1 < j → j < m + 1 → P (m + 1) (r' + 1) j →
    ∃ c : kˣ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G (r' + 1),
      Q.OjS (m + 1) (r' + 1) (j - 1) (fun s => ∫ x : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          η x * Φ ((lowerUnipotentRow (m + 1) (r' + 1) j x.1)⁻¹ * s * lowerUnipotentRow (m + 1) (r' + 1) j x.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) g₁.val g₂.val =
        ((‖algebraMap k Q.x.K c‖ * ‖algebraMap k Q.x.K (G.c.σ c)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) *
        Q.OjS (m + 1) (r' + 1) j (fun s => ∫ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          (∫ x : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) *
          Φ ((upperUnipotentColumn (m + 1) (r' + 1) j z.1)⁻¹ * s * upperUnipotentColumn (m + 1) (r' + 1) j z.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) g₁.val g₂.val
def SplitOrbitalStepZero : Prop := SplitOrbitalStepOn (F := F) (k := k) fun n r j => j + r ≤ n
def SplitOrbitalStepPos : Prop := SplitOrbitalStepOn (F := F) (k := k) fun n r j => n < j + r

def SplitLastOrbitUnfolding : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ c : kˣ,
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ g₁ g₂ : Q.x.G (r' + 1),
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ (((m + 1 : ℂ) - (r' + 1) - 1) / 2) * Q.OjS (m + 1) (r' + 1) m Φ g₁.val g₂.val =
        ((‖algebraMap k Q.x.K c‖ * ‖algebraMap k Q.x.K (G.c.σ c)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∫ b : QL.Tri (r' + 1) → Q.x.K,
          Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) Φ (Q.uT b * g₁.val) g₂.val (Q.eLastS (r' + 1)) * conj (Q.splitUnipotentCharacter b) ∂Measure.pi fun _ => Q.splitQuotientMeasure

def SplitOrbitalStepZeroAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalStepZero (F := F) (k := k)
def SplitOrbitalStepPosAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalStepPos (F := F) (k := k)
def SplitLastOrbitUnfoldingAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitLastOrbitUnfolding (F := F) (k := k)
def SplitIterationOfSteps : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalStepZero (F := F) (k := k) → SplitOrbitalStepPos (F := F) (k := k) → SplitLastOrbitUnfolding (F := F) (k := k) →
  SplitOrbitalIteration (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
