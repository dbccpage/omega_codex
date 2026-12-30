import Mathlib

noncomputable section

namespace AbcNumberFields.Torelli.Abel.OddHyperelliptic

open Complex Set Filter Topology OnePoint

variable (g : ℕ)

def affine : Set (ℂ × ℂ) := {p | p.2 ^ 2 = p.1 ^ (2 * g + 1) - 1}

theorem isClosed_affine : IsClosed (affine g) :=
  isClosed_eq (by fun_prop) (by fun_prop)

theorem locallyCompactSpace_affine : LocallyCompactSpace (affine g) :=
  (isClosed_affine g).locallyCompactSpace

abbrev Points := OnePoint (affine g)

variable {g}

def point (x y : ℂ) (h : y ^ 2 = x ^ (2 * g + 1) - 1) : Points g := ((⟨(x, y), h⟩ : affine g) : Points g)

def coordX : Points g → ℂ := OnePoint.rec 0 fun p => p.1.1

def coordY : Points g → ℂ := OnePoint.rec 0 fun p => p.1.2

theorem coordX_coe (p : affine g) : coordX (p : Points g) = p.1.1 := rfl

theorem coordY_coe (p : affine g) : coordY (p : Points g) = p.1.2 := rfl

theorem coordX_point (x y : ℂ) (h : y ^ 2 = x ^ (2 * g + 1) - 1) : coordX (point x y h) = x := rfl

theorem coordY_point (x y : ℂ) (h : y ^ 2 = x ^ (2 * g + 1) - 1) : coordY (point x y h) = y := rfl

theorem point_eq_coe (p : affine g) : point p.1.1 p.1.2 p.2 = (p : Points g) := rfl

theorem coe_eq_point (p : affine g) {x y : ℂ} (h : y ^ 2 = x ^ (2 * g + 1) - 1) :
    (p : Points g) = point x y h ↔ p.1.1 = x ∧ p.1.2 = y := by
  rw [point, OnePoint.coe_eq_coe, Subtype.ext_iff, Prod.ext_iff]

theorem continuous_fst : Continuous fun p : affine g => p.1.1 := by fun_prop

theorem continuous_snd : Continuous fun p : affine g => p.1.2 := by fun_prop

theorem eq_of_coord (p : affine g) : p.1.2 ^ 2 = p.1.1 ^ (2 * g + 1) - 1 := p.2

theorem isCompact_norm_le (R : ℝ) : IsCompact {p : affine g | ‖p.1.1‖ ≤ R} := by
  set B : ℝ := R ^ (2 * g + 1) + 1
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) B) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hemb : Topology.IsClosedEmbedding ((↑) : affine g → ℂ × ℂ) :=
    (isClosed_affine g).isClosedEmbedding_subtypeVal
  refine (hemb.isCompact_preimage hK).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) ?_
  intro p hp
  simp only [mem_preimage, mem_prod, Metric.mem_closedBall, dist_zero_right]
  refine ⟨hp, ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans hp
  have h2 : ‖p.1.2‖ ^ 2 ≤ B := by
    rw [← norm_pow, eq_of_coord p]
    calc ‖p.1.1 ^ (2 * g + 1) - 1‖ ≤ ‖p.1.1 ^ (2 * g + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ B := by
        rw [norm_pow, norm_one]
        have := pow_le_pow_left₀ (norm_nonneg _) hp (2 * g + 1)
        linarith
  by_cases h1 : ‖p.1.2‖ ≤ 1
  · have : 1 ≤ B := by have := pow_nonneg hR (2 * g + 1); linarith
    linarith
  · nlinarith [not_le.mp h1]

end AbcNumberFields.Torelli.Abel.OddHyperelliptic
