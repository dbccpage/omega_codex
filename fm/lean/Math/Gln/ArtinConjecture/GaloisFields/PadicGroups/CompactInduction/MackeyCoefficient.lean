import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.ConductorSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

def DeepMatrixCoefficient : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G) (m e : ℕ) (ϖ : Q.x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x) ℂ)
  (β : Matrix (Fin (m + 1)) (Fin (m + 1)) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x)) (L : Lam Q.x (m + 1)) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)),
    2 ≤ e → RamanujanSelberg.Unif Q.x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β → IsCInd σ₁ L →
    σ₂.Generic → Q.Dist σ₁ σ₂ → SplitAdditiveCharactersUnramified G Q → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ ∃ t : Fin (m + 1) → Q.x.Kˣ,
      (∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1), ‖((t i : Q.x.K) / (t ⟨i.val + 1, hi⟩ : Q.x.K))‖ = (Q.x.q : ℝ) ^ e) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ (z : Q.x.Kˣ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), IsIntegralUnitDet g ∧
        s = (z : Q.x.K) • (Matrix.diagonal (fun i => (t i : Q.x.K)) * g * Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K)))) ∧
      ∀ (s X : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖X i j‖ ≤ 1) →
        let g := Matrix.diagonal (fun i => (t i : Q.x.K)) * (1 + ((ϖ : Q.x.K) ^ e) • X) *
          Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K))
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (g⁻¹ * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧ Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * g) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s

def DeepFormalDegreeBound : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (e : ℕ) (ϖ : Q.x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x) ℂ) (β : Matrix (Fin (m + 1)) (Fin (m + 1)) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x))
    (L : Lam Q.x (m + 1)) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)), 2 ≤ e → RamanujanSelberg.Unif Q.x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly →
    L.Has e ϖ ψ₀ β → IsCInd σ₁ L → σ₂.Generic → Q.Dist σ₁ σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ j : ℤ, ‖s.det‖ = (Q.x.q : ℝ) ^ ((m + 1 : ℤ) * j)) →
      ∃ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b ∧ c / Module.finrank ℂ L.V ≤ b ∧ b ≤ C / Module.finrank ℂ L.V

def DeepDataC : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  DeepDataSt (F := F) (k := k)
def MatrixCoefficientOfMackey : Prop := MackeyDiagonalEigenvector → EllipticLevelIsSupercuspidal → WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → DeepMatrixCoefficient
def FormalDegreeOfIntertwining : Prop := OnlyCenterCompactIntertwines → EllipticLevelIsSupercuspidal → WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → DeepFormalDegreeBound
def DeepAsm : Prop := EllipticIsCompactInduction → CliffordInducingTypeDimensionBound → DeepMatrixCoefficient → DeepFormalDegreeBound → DeepDataC
def DeepTestFunctionAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  DeepTestFunctionOfData (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
