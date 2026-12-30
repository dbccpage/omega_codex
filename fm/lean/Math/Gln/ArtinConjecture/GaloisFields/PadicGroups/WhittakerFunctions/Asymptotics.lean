import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

def RecDir {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (W : x.G n → ℂ) (i : Fin n) (c : ℕ) (Q : Polynomial ℂ) : Prop :=
  ∀ (ν : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n), (∀ h : i.val + 1 < n, ν ⟨i.val + 1, h⟩ + c ≤ ν i) →
    ∑ j ∈ Finset.range (Q.natDegree + 1),
      Q.coeff j * LocalCorrespondence.ev W (diagonal (fun l => (D.ϖ ^ (ν l + (j : ℤ) * (if l.val ≤ i.val then 1 else 0))).val) * k.1.val) = 0
def HasNoncentralRecurrences {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (W : x.G n → ℂ) : Prop :=
  ∃ c : ℕ, ∀ i : Fin n, i.val + 1 < n → ∃ Q : Polynomial ℂ, Q.Monic ∧
    (∀ ζ ∈ Q.roots, ‖ζ‖ ≤ (x.q : ℝ) ^ (((i.val : ℝ) + 1) / 2)) ∧ RecDir D W i c Q
def HasBoundedCentralEigenvalue {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (W : x.G n → ℂ) : Prop :=
  ∃ ζ : ℂ, (x.q : ℝ) ^ (-(n : ℝ) / 2) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ (x.q : ℝ) ^ ((n : ℝ) / 2) ∧
    ∀ (ν : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n), LocalCorrespondence.ev W (diagonal (fun l => (D.ϖ ^ (ν l + 1)).val) * k.1.val) = ζ * LocalCorrespondence.ev W (diagonal (fun l => (D.ϖ ^ (ν l)).val) * k.1.val)

def WhittakerJacquetRecurrence : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle), Continuous ψ →
  ψ ≠ 1 → σ.Generic → HasExponentsBelowHalf σ → ∀ W ∈ σ.Wh ψ, HasNoncentralRecurrences D W
def CentralCharacterModulusBound : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle), Continuous ψ →
  ψ ≠ 1 → σ.Generic → HasExponentsBelowHalf σ → ∀ W ∈ σ.Wh ψ, HasBoundedCentralEigenvalue D W
def WhittakerGaugeBoxReduction : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (W : x.G n → ℂ),
  GaugeW D (fun _ : Unit => W) → HasNoncentralRecurrences D W → HasBoundedCentralEigenvalue D W → GaugeA D W ((x.q : ℝ) ^ (2 * n))

def WhittakerJacquetRecurrenceClaim : Prop := WhittakerJacquetRecurrence
def CentralCharacterModulusClaim : Prop := CentralCharacterModulusBound
def WhittakerGaugeBoxReductionClaim : Prop := WhittakerGaugeBoxReduction
def UniformWhittakerGaugeOfParts : Prop := WGauge1St → WhittakerJacquetRecurrence → CentralCharacterModulusBound → WhittakerGaugeBoxReduction → WGaugeUSt
end ArtinGalois.EllipticWhittakerLocal
