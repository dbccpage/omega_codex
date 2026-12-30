import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Laws

open Discrete Discrete.PartitionProfile CatZeroCone EuclideanCone ValuedModule ModP
open Symmetry (rotation)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace GaussianModel

variable {K : Type} [Field K] {G : GaussianModel K}

theorem rotation_smul_filtration {c : Fin 2 → ℝ≥0} (unit : c 0 ^ 2 + c 1 ^ 2 = 1) (x) :
    rotation unit • G.filtration x = G.filtration (x.rotate c) :=
  (G.filtration_smul _ x).symm

local notation "ι" => Symmetry.copy

variable (G) in
theorem filtration_rotate (c x) : G.filtration (rotate c x) =
    ι 0 • G.filtration (c 0 • x) ∔ ι 1 • G.filtration (c 1 • x) := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  obtain ⟨k, moved⟩ := exists_smul_rotate g
  simp only [rotation_smul_filtration]
  simp [← localPerm_nnreal_smul_comm, ← moved, ← smul_filtration, ← ofCoeffs_smul, rotate_ofCoeffs,
    rotateCoeffs, G.filtration_ofCoeffs_add, group_smul_coneAdd]

variable (G) in
theorem inner_copy_filtration (x y : PartitionProfile) :
    ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫ = 0 := by
  let B (x y) := ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫
  have renamed (g g' : LocalPerm) (x y) : B (g • x) (g' • y) = B x y := by
    obtain ⟨k, hk⟩ := exists_smul_rotate_of_eq ![g, g']
    simp only [B, rotation_smul_filtration]
    rw [← hk _ g x (by simp), ← hk _ g' y (by simp), ← smul_filtration, ← smul_filtration,
      inner_group_smul]
  have copied (x y i j) : ⟪ι 0 • ι i • G.filtration x, ι 1 • ι j • G.filtration y⟫ = B x y := by
    obtain ⟨g, eq⟩ := (x.eventually_smul_eq_copy i).exists
    obtain ⟨g', eq'⟩ := (y.eventually_smul_eq_copy j).exists
    rw [rotation_smul_filtration _ x, rotation_smul_filtration _ y, ← eq, ← eq']
    exact renamed ..
  have nonpos (x y) : B x y ≤ 0 := by
    let c : Fin 2 → ℝ≥0 := ![3 / 5, 4 / 5]
    have unit : c 0 ^ 2 + c 1 ^ 2 = 1 := by norm_num [c]
    obtain ⟨e, exchange⟩ := exists_eventually_smul_rotate_rotate
    obtain ⟨g, eq, eq'⟩ :=
      ((exchange (Pi.single 0 1) c x).and (exchange (Pi.single 1 1) c y)).exists
    have keeps : B (x.rotate c) (y.rotate c) = B x y := by
      simp only [B, rotation_smul_filtration]
      rw [← inner_group_smul g, smul_filtration, smul_filtration, eq, eq',
        ← rotation_smul_filtration unit, ← rotation_smul_filtration unit, inner_group_smul]
    have grows : (c 0 + c 1) ^ 2 * B x y ≤ B (x.rotate c) (y.rotate c) := by
      simp only [B, G.filtration_rotate, group_smul_coneAdd]
      grw [← le_inner_coneAdd_coneAdd]
      simp only [B, copied, G.filtration_nnreal_smul, smul_comm (ι _), inner_smul_smul, sq, add_mul,
        mul_add, mul_comm, le_refl]
    norm_num [keeps, c] at grows
    linarith
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  obtain ⟨g', η, rfl⟩ := y.exists_eq
  have cancel : B (ofCoeffs ξ) (ofCoeffs η) + B (ofCoeffs ξ) (ofCoeffs (-η)) = 0 := by
    simpa only [B, rotation_smul_filtration, rotate_ofCoeffs, map_neg] using! G.splits_ofCoeffs ..
  linarith [renamed g g' (ofCoeffs ξ) (ofCoeffs η), nonpos (ofCoeffs ξ) (ofCoeffs η),
    nonpos (ofCoeffs ξ) (ofCoeffs (-η))]

end GaussianModel
