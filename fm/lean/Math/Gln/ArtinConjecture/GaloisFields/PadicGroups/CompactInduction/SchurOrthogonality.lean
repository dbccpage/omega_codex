import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def FDOrthSt : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (e : ℕ) (ϖ : Q.x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x) ℂ) (β : Matrix (Fin (m + 1)) (Fin (m + 1)) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x))
    (L : Lam Q.x (m + 1)) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)), 2 ≤ e → RamanujanSelberg.Unif Q.x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly →
    L.Has e ϖ ψ₀ β → IsCInd σ₁ L → σ₂.Generic → Q.Dist σ₁ σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      (∀ g : Q.x.G (m + 1), W₁ g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ ((m + 1 : ℤ) * j)) →
      (∀ g : Q.x.G (m + 1), W₂ g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ ((m + 1 : ℤ) * j)) →
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Wb₁ ∈ σ₁.Wh Q.D.ψ, ∃ Wb₂ ∈ σ₂.Wh Q.D.ψ⁻¹, Wb₁ 1 * Wb₂ 1 = 1 ∧
          ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
            Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = (lam : ℂ) * (kirD Q.D Wb₁ u₁ * kirD Q.D Wb₂ u₂)

def FDSizeSt : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (e : ℕ) (ϖ : Q.x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x) ℂ) (β : Matrix (Fin (m + 1)) (Fin (m + 1)) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ Q.x))
    (L : Lam Q.x (m + 1)) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)), 2 ≤ e → RamanujanSelberg.Unif Q.x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly →
    L.Has e ϖ ψ₀ β → IsCInd σ₁ L → σ₂.Generic → Q.Dist σ₁ σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      (∀ g : Q.x.G (m + 1), W₁ g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ ((m + 1 : ℤ) * j)) →
      (∀ g : Q.x.G (m + 1), W₂ g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ ((m + 1 : ℤ) * j)) →
      ∀ (lam : ℝ), ∀ Wb₁ ∈ σ₁.Wh Q.D.ψ, ∀ Wb₂ ∈ σ₂.Wh Q.D.ψ⁻¹, Wb₁ 1 * Wb₂ 1 = 1 →
        (∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
          Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = (lam : ℂ) * (kirD Q.D Wb₁ u₁ * kirD Q.D Wb₂ u₂)) →
        c / Module.finrank ℂ L.V ≤ lam ∧ lam ≤ C / Module.finrank ℂ L.V

def D7Orth : Prop := OnlyCenterCompactIntertwines → MackeyCompactInductionSupercuspidal → EllipticLevelIsSupercuspidal → SupercuspidalWhittakerMirabolicSupport → KirillovContainsFiniteDoubleCosetSupport → WhittakerFunctionalUnique → CSuppSt → PerFormSt → PairCIndSt →
  WhittakerSupportClassShift → DualWhittakerSupportClassShift → IndepSt → NondegSt → FDOrthSt
def D7Size : Prop := ExplicitWhittakerVector → DualCompactInductionWhittakerVector → EllipticLevelIsSupercuspidal → SupercuspidalWhittakerMirabolicSupport → WhittakerFunctionalUnique → PerFormSt → PairCIndSt → FDSizeSt
def D7Join : Prop := FDOrthSt → FDSizeSt → FDegSt
end ArtinGalois.EllipticWhittakerLocal
