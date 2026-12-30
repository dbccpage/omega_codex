import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Defs

noncomputable section
namespace FiniteCoverTheory.Converse.Scene
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z)

structure Picture (x B ε : ℝ) (V : L.SubspaceFlag) (Λ : Fin 2 → L.SubspaceFlag) (Ξ : Z → L.SubspaceFlag) (label : GalQ → L.SubspaceFlag) : Prop where
  one_le : 1 ≤ x
  global : S.IsGlobal ε V
  contains : S.Contains x 1 ε V Ξ
  const (i) : (Λ i).In S.ConstW
  moment (i) : (Λ i).MomentLE B
  opposite (i) : ‖V + Λ i‖ ≤ ε
  cells : CellIn S.InGaussianSubspaces Ξ
  moment_cell (z) : (Ξ z).MomentLE B
  norm_le (z) : ‖Ξ z‖ ^ 2 ≤ 1 + ε
  locally : IsLocallyConstant label
  on_label (σ) : (label σ).In S.InGaussianSubspaces
  moment_label (σ) : (label σ).MomentLE B
  near (σ) : d2 (label σ) (Λ 0) ^ 2 ≤ 1 + ε
  blind (z) : -ε ≤ pair (Ξ z) (label (S.T.galois z))

class HasTubes : Prop where
  out (J : ℕ) {e : ℂ} {O : Set ℂ} (B : ℝ) : ‖e‖ = 1 → IsOpen O → O.Nonempty → (∀ s ∈ O, 0 < s.re ∧ ‖s‖ < (20 * (J + 1) : ℝ)⁻¹) →
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ x in atTop, ∀ V Λ Ξ label, S.Picture x B δ V Λ Ξ label → ∀ N ∈ 𝓝 (1 : Z), ∃ (φ : L.SubspaceFlag → ℝ) (z g : Z), ∃ step ∈ O,
      |Z.pos z| ≤ 1 ∧ φ 0 = 0 ∧ (∀ i, φ (Λ i) ≤ -1 / 2) ∧
      (∀ y y' : L.SubspaceFlag, y.In S.ConstW → y'.In S.ConstW → φ y - φ y' ≤ 2 * d2 y y' ∧ φ y + φ y' ≤ φ (y + y')) ∧
      ∀ i < J, ∀ (y : L.SubspaceFlag) (a : ℝ), y.In S.ConstW → y.MomentLE B →
        (∀ s : ℂ, ‖s‖ ≤ 1 → |(s / e).re| ≤ x⁻¹ → ∀ u ∈ N, a ≤ pair (Ξ (z * (g * S.ι (expUnit (i * step + s)) * g⁻¹) * u)) y) → a - ε ≤ φ y

end FiniteCoverTheory.Converse.Scene
