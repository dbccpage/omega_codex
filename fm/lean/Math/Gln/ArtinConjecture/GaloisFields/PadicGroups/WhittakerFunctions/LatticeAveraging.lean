import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

instance gMeas (x : LocalCorrespondence.LF) (n : ℕ) : MeasurableSpace (x.G n) := borel _

def unipotentOfColumn {K : Type} [Field K] {n : ℕ} (j : Fin n) (z : Fin j.val → K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i c =>
  if i = c then 1 else if h : c = j ∧ i.val < j.val then z ⟨i.val, h.2⟩ else 0
def columnLattice₃ {x : LocalCorrespondence.LF} {n : ℕ} (j : Fin n) (m : ℕ) : Set (Fin j.val → x.K) := {z | ∀ i, ‖z i‖ ≤ (x.q : ℝ) ^ m}
def colAvg {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (j : Fin n) (m : ℕ) (W : x.G n → ℂ) (g : x.G n) : ℂ :=
  ((Measure.pi fun _ : Fin j.val => D.dx) (columnLattice₃ (x := x) j m)).toReal⁻¹ *
  ∫ z in columnLattice₃ (x := x) j m, (if h : 0 < j.val then (D.ψ (z ⟨j.val - 1, by omega⟩) : ℂ) else 1) *
    LocalCorrespondence.ev W (g.val * unipotentOfColumn j z) ∂Measure.pi fun _ => D.dx
def pAvg {x : LocalCorrespondence.LF} {n : ℕ} (μ : Measure (x.G n)) (W : x.G n → ℂ) (g : x.G n) : ℂ := ∫ p, W (g * p) ∂μ
def latticeAveragedWhittaker {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r' : ℕ} (μ : Measure (x.G (r' + 1))) (m : Fin (r' + 1) → ℕ)
    (W : x.G (r' + 1) → ℂ) : x.G (r' + 1) → ℂ :=
  pAvg μ ((List.finRange (r' + 1)).reverse.foldr (fun j V => if 0 < j.val then colAvg D j (m j) V else V) W)

def AvgSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (r' : ℕ) (σ' : LocalCorrespondence.Irr x (r' + 1)), σ'.Generic →
  ∀ (P0 : Subgroup (x.G (r' + 1))), IsCompact (P0 : Set (x.G (r' + 1))) →
    (∃ O : Set (x.G (r' + 1)), IsOpen O ∧ (P0 : Set (x.G (r' + 1))) =
      O ∩ {g | ∀ i, g.val (Fin.last r') i = if i = Fin.last r' then 1 else 0}) →
  ∀ μ : Measure (x.G (r' + 1)), IsProbabilityMeasure μ → μ (P0 : Set (x.G (r' + 1)))ᶜ = 0 →
    (∀ p ∈ P0, μ.map (fun g => p * g) = μ) →
  ∀ W ∈ σ'.Wh D.ψ⁻¹, ∃ m₀ : ℕ, ∀ m : Fin (r' + 1) → ℕ, (∀ j : Fin (r' + 1), 1 ≤ j.val → m₀ ≤ m j) →
    (∀ j : Fin (r' + 1), ∀ hj : j.val + 1 < r' + 1, 1 ≤ j.val → (r' + 2) * m j + m₀ ≤ m ⟨j.val + 1, hj⟩) →
    latticeAveragedWhittaker D μ m W ∈ σ'.Wh D.ψ⁻¹ ∧
    (∀ (h : x.G r') (c : Fin r' → x.K), LocalCorrespondence.ev (latticeAveragedWhittaker D μ m W) (mirabolicMatrix h.val c) ≠ 0 →
      ∃ (u p : x.G (r' + 1)), (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ p ∈ P0 ∧ mirabolicMatrix h.val c = u.val * p.val) ∧
    (∀ p ∈ P0, latticeAveragedWhittaker D μ m W p = latticeAveragedWhittaker D μ m W 1) ∧
    ((∀ (h : x.G r') (c : Fin r' → x.K), LocalCorrespondence.ev (latticeAveragedWhittaker D μ m W) (mirabolicMatrix h.val c) = 0) ∨ latticeAveragedWhittaker D μ m W 1 ≠ 0)

def Avg : Prop := AvgSt
end ArtinGalois.EllipticWhittakerLocal
