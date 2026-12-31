import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.DeterminantRangeBound
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def DeepMatrixCoefficientUniformSize : Prop := ∀ (m : ℕ), ∃ O : ℝ, 0 < O ∧ ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G), SplitAdditiveCharactersUnramified G Q → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C : ℝ, 0 < C ∧
  ∀ (e : ℕ) (ϖ : Q.x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x) ℂ)
  (β : Matrix (Fin (m + 1)) (Fin (m + 1)) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x)) (L : Lam Q.x (m + 1)) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)),
    2 ≤ e → RamanujanSelberg.Unif Q.x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β → IsCInd σ₁ L →
    σ₂.Generic → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ ∃ t : Fin (m + 1) → Q.x.Kˣ,
      (∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1), ‖((t i : Q.x.K) / (t ⟨i.val + 1, hi⟩ : Q.x.K))‖ = (Q.x.q : ℝ) ^ e) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ (z : Q.x.Kˣ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), IsIntegralUnitDet g ∧
        s = (z : Q.x.K) • (Matrix.diagonal (fun i => (t i : Q.x.K)) * g * Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K)))) ∧
      (∀ (s X : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖X i j‖ ≤ 1) →
        let g := Matrix.diagonal (fun i => (t i : Q.x.K)) * (1 + ((ϖ : Q.x.K) ^ e) • X) *
          Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K))
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (g⁻¹ * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧ Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * g) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s) ∧
      ∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → ‖Q.SplitTestFunctionOfWhittaker W₁ W₂ s‖ ≤ C * (Q.x.q : ℝ) ^ (O * e)

def DeepData3St : Prop := ∀ (m : ℕ), ∃ O : ℝ, 0 < O ∧ ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G), Odd (m + 1) → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ ∃ t : Fin (m + 1) → Q.x.Kˣ,
      (∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
        c * (Q.x.q : ℝ) ^ e ≤ ‖((t i : Q.x.K) / (t ⟨i.val + 1, hi⟩ : Q.x.K))‖ ∧
        ‖((t i : Q.x.K) / (t ⟨i.val + 1, hi⟩ : Q.x.K))‖ ≤ C * (Q.x.q : ℝ) ^ e) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ (z : Q.x.Kˣ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), IsIntegralUnitDet g ∧
        s = (z : Q.x.K) • (Matrix.diagonal (fun i => (t i : Q.x.K)) * g * Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K)))) ∧
      (∀ (s X : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖X i j‖ ≤ 1) →
        let g := Matrix.diagonal (fun i => (t i : Q.x.K)) * (1 + ((Q.D.ϖ : Q.x.K) ^ e) • X) *
          Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K))
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (g⁻¹ * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧ Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * g) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s) ∧
      (∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → ‖Q.SplitTestFunctionOfWhittaker W₁ W₂ s‖ ≤ C * (Q.x.q : ℝ) ^ (O * e)) ∧
      ∃ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b ∧ c * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) ≤ b ∧
        b ≤ C * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ))

def DeepTestFunctionUniformSize : Prop := ∀ (m : ℕ), ∃ O : ℝ, 0 < O ∧ ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G), Odd (m + 1) → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ → ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧
      Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧ (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧
      (∃ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b ∧ c * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) ≤ b ∧
        b ≤ C * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ))) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∀ (r : ℕ) (hr : r ≤ m + 1), 1 ≤ r → 2 * r < m + 1 →
        ‖ArtinGalois.KA.lowMinor s r hr‖ * ‖ArtinGalois.KA.lowMinor s⁻¹ r hr‖ ≤ C * (Q.y.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.K, z ≠ 0 ∧ ∀ a b : Fin (m + 1),
        ‖z * s a b‖ ≤ C * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) ∧
        ‖z⁻¹ * s⁻¹ a b‖ ≤ C * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) ∧
      (∀ (x s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ a b : Fin (m + 1),
        ‖(x - 1) a b‖ ≤ C⁻¹ * (Q.x.q : ℝ) ^ (-(e : ℝ)) * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) →
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (x * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧ Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * x) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s) ∧
      ∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → ‖Q.SplitTestFunctionOfWhittaker W₁ W₂ s‖ ≤ C * (Q.x.q : ℝ) ^ (O * e)

def DeepUniformSizeOfPairing : Prop := CompactInductionWhittakerVector → DualCompactInductionWhittakerVector → PairCIndSt → PerFormSt → WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → EllipticLevelIsSupercuspidal → DeepMatrixCoefficientUniformSize
def D9DeepAsm4 : Prop := LocalCorrespondence.LocalDataNonempty → EllipticIsCompactInduction → CliffordInducingTypeDimensionBound → DeepMatrixCoefficientUniformSize → DeepFormalDegreeBound → DeepData3St
def DeepTestFunctionUniformOfData : Prop := DeepData3St → EllipticLevelIsSupercuspidal →
  (∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitWhittakerProductFormula (F := F) (k := k)) →
  DeepTestFunctionUniformSize
end ArtinGalois.EllipticWhittakerLocal
