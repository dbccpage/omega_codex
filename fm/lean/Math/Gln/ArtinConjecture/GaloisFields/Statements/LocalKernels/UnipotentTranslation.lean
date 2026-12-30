import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.LatticeAveraging
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralSteps
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.EllipticWhittakerLocal

def RightEq : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L L' : ℕ) (B B' : ℝ)
  (u : RamanujanSelberg.G k r), Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob j B w →
  Z.InPoincareClosure Sg (fun g => w (g * u)) → 0 < L' → Lev L' (fun g => w (g * u)) → 0 ≤ B' → Z.Sob j B' (fun g => w (g * u)) →
  u ∈ AdelicUpperUnipotent k r → (∀ v ∉ Sg, cpt v u = 1) →
  ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg (fun g => w (g * u)) ν' d' → ∀ F : Dat k → ℂ, IsBoundedMeasurable₃ F →
    ∫ x, F x * d' x ∂ν' = Z.χ u * ∫ x, F x * d x ∂ν
def NRightEq : Prop := SMa' → RightEq

section loc
variable {x : LocalCorrespondence.LF}
def colAdj (D : LocalCorrespondence.Ms x) {n : ℕ} (j : Fin n) (m : ℕ) (h : x.G n → ℂ) (g : x.G n) : ℂ :=
  ((Measure.pi fun _ : Fin j.val => D.dx) (columnLattice₃ (x := x) j m)).toReal⁻¹ *
  ∫ z in columnLattice₃ (x := x) j m, (if hj : 0 < j.val then (D.ψ (z ⟨j.val - 1, by omega⟩) : ℂ) else 1) *
    LocalCorrespondence.ev h (g.val * unipotentOfColumn j (-z)) ∂Measure.pi fun _ => D.dx
def pAdj {n : ℕ} (μ : Measure (x.G n)) (h : x.G n → ℂ) (g : x.G n) : ℂ := ∫ p, h (g * p⁻¹) ∂μ
def avgAdj (D : LocalCorrespondence.Ms x) {r' : ℕ} (μ : Measure (x.G (r' + 1))) (m : Fin (r' + 1) → ℕ)
    (h : x.G (r' + 1) → ℂ) : x.G (r' + 1) → ℂ :=
  (List.finRange (r' + 1)).foldr (fun j V => if 0 < j.val then colAdj D j (m j) V else V) (pAdj μ h)
def kernelAverageTwoVariables (D₁ D₂ : LocalCorrespondence.Ms x) {r' : ℕ} (μ : Measure (x.G (r' + 1))) (m : Fin (r' + 1) → ℕ)
    (K2 : x.G (r' + 1) → x.G (r' + 1) → ℂ) (c₁ c₂ : x.G (r' + 1)) : ℂ :=
  latticeAveragedWhittaker D₁ μ m (fun a₁ => latticeAveragedWhittaker D₂ μ m (fun a₂ => K2 a₁ a₂) c₂) c₁
def unitriangularOfEntries {n : ℕ} (b : QL.Tri n → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0
end loc

def LocAdj : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (r' : ℕ) (μ : Measure (x.G (r' + 1))), μ.IsHaarMeasure →
  μ.IsMulRightInvariant → ∀ P0 : Subgroup (x.G (r' + 1)), IsCompact (P0 : Set (x.G (r' + 1))) →
  ∀ μ0 : Measure (x.G (r' + 1)), IsProbabilityMeasure μ0 → μ0 (P0 : Set (x.G (r' + 1)))ᶜ = 0 →
  ∀ (m : Fin (r' + 1) → ℕ) (h W : x.G (r' + 1) → ℂ), IsLocallyConstant h → HasCompactSupport h → IsLocallyConstant W →
    ∫ g, avgAdj D μ0 m h g * W g ∂μ = ∫ g, h g * latticeAveragedWhittaker D μ0 m W g ∂μ

def LocalAverageSpecial : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (r' : ℕ) (σ : LocalCorrespondence.Irr x (r' + 1)), σ.Generic →
  ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
  ∀ P0 : Subgroup (x.G (r' + 1)),
    (P0 : Set (x.G (r' + 1))) = {g | g.val ∈ V ∧ ∀ i, g.val (Fin.last r') i = if i = Fin.last r' then 1 else 0} →
    IsCompact (P0 : Set (x.G (r' + 1))) → (∃ O : Set (x.G (r' + 1)), IsOpen O ∧ (P0 : Set (x.G (r' + 1))) =
      O ∩ {g | ∀ i, g.val (Fin.last r') i = if i = Fin.last r' then 1 else 0}) →
  ∀ μ0 : Measure (x.G (r' + 1)), IsProbabilityMeasure μ0 → μ0 (P0 : Set (x.G (r' + 1)))ᶜ = 0 →
    (∀ p ∈ P0, μ0.map (fun g => p * g) = μ0) →
  ∀ W ∈ σ.Wh D.ψ⁻¹, ∃ m₀ : ℕ, ∀ m : Fin (r' + 1) → ℕ, (∀ j : Fin (r' + 1), 1 ≤ j.val → m₀ ≤ m j) →
    (∀ j : Fin (r' + 1), ∀ hj : j.val + 1 < r' + 1, 1 ≤ j.val → (r' + 2) * m j + m₀ ≤ m ⟨j.val + 1, hj⟩) →
    latticeAveragedWhittaker D μ0 m W = 0 ∨ ∃ (c : ℂ) (W' : x.G (r' + 1) → ℂ), W' ∈ σ.Wh D.ψ⁻¹ ∧ SpecialD D V W' ∧ latticeAveragedWhittaker D μ0 m W = c • W'

def LocalKernelSpecialSplit : Prop := ∀ (x : LocalCorrespondence.LF) (D₁ D₂ : LocalCorrespondence.Ms x) (r' : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr x (r' + 1)), σ₁.Generic → σ₂.Generic →
  ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
  ∀ P0 : Subgroup (x.G (r' + 1)),
    (P0 : Set (x.G (r' + 1))) = {g | g.val ∈ V ∧ ∀ i, g.val (Fin.last r') i = if i = Fin.last r' then 1 else 0} →
    IsCompact (P0 : Set (x.G (r' + 1))) → (∃ O : Set (x.G (r' + 1)), IsOpen O ∧ (P0 : Set (x.G (r' + 1))) =
      O ∩ {g | ∀ i, g.val (Fin.last r') i = if i = Fin.last r' then 1 else 0}) →
  ∀ μ0 : Measure (x.G (r' + 1)), IsProbabilityMeasure μ0 → μ0 (P0 : Set (x.G (r' + 1)))ᶜ = 0 →
    (∀ p ∈ P0, μ0.map (fun g => p * g) = μ0) →
  ∀ K2 : x.G (r' + 1) → x.G (r' + 1) → ℂ, (∀ c₂, (fun c₁ => K2 c₁ c₂) ∈ σ₁.Wh D₁.ψ⁻¹) →
    (∀ c₁, (fun c₂ => K2 c₁ c₂) ∈ σ₂.Wh D₂.ψ⁻¹) →
    (∃ U₁ U₂ : Subgroup (x.G (r' + 1)), IsOpen (U₁ : Set (x.G (r' + 1))) ∧ IsOpen (U₂ : Set (x.G (r' + 1))) ∧
      ∀ c₁ c₂, ∀ p₁ ∈ U₁, ∀ p₂ ∈ U₂, K2 (c₁ * p₁) (c₂ * p₂) = K2 c₁ c₂) →
  ∃ m₀ : ℕ, ∀ m : Fin (r' + 1) → ℕ, (∀ j : Fin (r' + 1), 1 ≤ j.val → m₀ ≤ m j) →
    (∀ j : Fin (r' + 1), ∀ hj : j.val + 1 < r' + 1, 1 ≤ j.val → (r' + 2) * m j + m₀ ≤ m ⟨j.val + 1, hj⟩) →
    (∀ c₁ c₂, kernelAverageTwoVariables D₁ D₂ μ0 m K2 c₁ c₂ = 0) ∨ ∃ (C : ℂ) (W₁ W₂ : x.G (r' + 1) → ℂ), W₁ ∈ σ₁.Wh D₁.ψ⁻¹ ∧
      W₂ ∈ σ₂.Wh D₂.ψ⁻¹ ∧ SpecialD D₁ V W₁ ∧ SpecialD D₂ V W₂ ∧ ∀ c₁ c₂, kernelAverageTwoVariables D₁ D₂ μ0 m K2 c₁ c₂ = C * W₁ c₁ * W₂ c₂

def HaarMeasureUnipotentDisintegration : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (μ : Measure (x.G n)), μ.IsHaarMeasure →
  ∃ c : ℝ, 0 < c ∧ ∀ f : x.G n → ℂ, IsLocallyConstant f → HasCompactSupport f →
    ∫ g, f g ∂μ = (c : ℂ) * LocalCorrespondence.iwasawaIntegral₂ D fun a : x.G n =>
      ∫ b : QL.Tri n → x.K, LocalCorrespondence.ev f (unitriangularOfEntries b * a.val) ∂Measure.pi fun _ => D.dx

end ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging
