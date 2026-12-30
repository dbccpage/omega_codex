import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.AbsoluteConvergence
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QS
variable {G : Glob F k} (Q : QS G)
def SplitUnfoldingIntegrand (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (c₁ c₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (b : (QL.Tri r → Q.x.K) × (QL.Tri r → Q.x.K))
    (y : ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K)) : ℂ :=
  Φ ((upperLeftBlockEmbed n (Q.uT b.1 * c₁) * Q.splitLocalYElement n r y.1.1 y.1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n (Q.uT b.2 * c₂) * Q.splitLocalYElement n r 0 y.2)) *
    conj (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r y.1.1 y.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 y.2) * conj (Q.splitUnipotentCharacter b.1) * Q.splitUnipotentCharacter b.2
def SplitSliceProductMeasure (n r : ℕ) : Measure (((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K)) :=
  ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (Measure.pi fun _ => Q.D.dx)
end QS

def SplitPointwiseUnfolding : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), a₁.det ≠ 0 → a₂.det ≠ 0 →
    (∫⁻ b, ∫⁻ y, (‖Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ ((-(2 * Q.dv)) • a₁) ((2 * Q.dv) • a₂) b y‖₊ : ENNReal)
        ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) =
      ENNReal.ofReal ((‖a₁.det‖ * ‖a₂.det‖) ^ (-((m + 1 : ℝ) - (r' + 1) - 1))) *
      (∫⁻ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
          (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) a₁ a₂ p‖₊ : ENNReal)
        ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) ∧
    ((∫⁻ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
          (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) a₁ a₂ p‖₊ : ENNReal)
        ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) < ⊤ →
      ∫ b, ∫ y, Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ ((-(2 * Q.dv)) • a₁) ((2 * Q.dv) • a₂) b y
          ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) =
        ((‖a₁.det‖ * ‖a₂.det‖ : ℝ) : ℂ) ^ (-((m + 1 : ℂ) - (r' + 1) - 1)) *
        ∫ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          (∫ p, Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) a₁ a₂ p ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)))

def SplitPointwiseUnfoldingAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitPointwiseUnfolding (F := F) (k := k)
def SplitUnfoldingOfPointwise : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  SplitOrbitalZetaAbsConvergent (F := F) (k := k) → SplitPointwiseUnfolding (F := F) (k := k) → SplitZetaUnfolding (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
