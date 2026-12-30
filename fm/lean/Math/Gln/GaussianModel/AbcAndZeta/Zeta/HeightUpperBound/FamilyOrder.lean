import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Lattice
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.CoordinateSums
import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Γ Δ : Type} [Fintype Γ]
  [Fintype Δ] [Nonempty Δ] {δ : ℝ}

theorem one_comap [Nonempty Γ] {π : Γ → Δ} (hπ : IsBalanced π) :
    (1 : CenteredFamily X Δ).comap π hπ = infoComp X π :=
  infoComp_comap hπ

section Mass

variable {x y : CenteredFamily X Δ}

theorem inner_coneAdd_one (x y : CenteredFamily X Δ) : ⟪x ∔ y, 1⟫ = ⟪x, 1⟫ + ⟪y, 1⟫ := by
  simp only [inner_comm _ (1 : CenteredFamily X Δ), CenteredFamily.inner_one_add]

theorem inner_comap_one [Nonempty Γ] (x : CenteredFamily X Δ) {π : Γ → Δ} (hπ : IsBalanced π) :
    ⟪x.comap π hπ, 1⟫ = ⟪x, 1⟫ := by
  rw [inner_comm, CenteredFamily.inner_one_comap, inner_comm]

theorem norm_one : ‖(1 : CenteredFamily X Δ)‖ = √(Real.log (Fintype.card Δ)) := by
  rw [← norm_one_sq (X := X), Real.sqrt_sq (EuclideanCone.norm_nonneg _)]

theorem inner_one_one :
    ⟪(1 : CenteredFamily X Δ), 1⟫ = Real.log (Fintype.card Δ) := (inner_self _).trans norm_one_sq

variable {α : Type} (ψ : Δ → α)

theorem inner_infoComp_one {D} (hD : Uniform D) : ⟪infoComp X ψ, 1⟫ = entropy (ψ ∘ D) := by
  rw [← CenteredFamily.inner_apply _ _ D, CenteredFamily.one_apply hD,
    infoComp_apply _ hD, inner_comm,
    hD.inner_info (.comp_left .rfl _), norm_info_sq (hD.isLocal.comp ψ)]

end Mass

variable [AddCommGroup Γ] {f : Δ → Γ} {p q : CenteredFamily X Γ}

theorem _root_.ModP.CenteredFamily.LeAlong.coneSum {ι : Type} {s : Finset ι} {w : ι → ℝ≥0}
    {x : ι → CenteredFamily X Γ} {z : CenteredFamily X Δ}
    (h : ∀ i, LeAlong f (x i) z δ) :
    LeAlong f (coneSum s fun i => w i • x i) ((∑ i ∈ s, w i) • z) ((∑ i ∈ s, w i) * δ) := by
  simp only [EuclideanCone.coneSum, ← s.sum_map_toList]
  induction s.toList with
  | nil => simpa using .zero_left
  | cons i l ih => simpa [add_mul, smul_coneAdd_smul] using ((h i).smul_mul (w i)).coneAdd ih

variable (h : LeAlong id p q δ)
include h

theorem _root_.ModP.CenteredFamily.LeAlong.inner_le_inner_meet (y : CenteredFamily X Γ) :
    ⟪p, y⟫ ≤ ⟪p.meet q, y⟫ + δ * ‖y‖ :=
  inner_le_inner_add_of_dist_le ((dist_comm ..).trans_le (h.dist_meetAlong_le (g := .id Γ))) y

theorem _root_.ModP.CenteredFamily.LeAlong.inner_one_le :
    ⟪p, 1⟫ ≤ ⟪q, 1⟫ + δ * ‖(1 : CenteredFamily X Γ)‖ := by
  have forget : ⟪p.meet q, 1⟫ ≤ ⟪q.comap _ (isBalanced_snd (α := Γ)), 1⟫ := by
    rw [CenteredFamily.meet, CenteredFamily.meetAlong, CenteredFamily.prod, coneAdd_comm]
    exact CenteredFamily.inner_map_add_comap_one_le
      ((Equiv.prodShear (.refl Γ) .addLeft).trans (.prodComm ..)).bijective ..
  grw [h.inner_le_inner_meet, forget, inner_comap_one]

variable [hq : q.IsSelfAbsorbing]

theorem _root_.ModP.CenteredFamily.LeAlong.inner_le_add (y : CenteredFamily X Γ) :
    ⟪y, p⟫ ≤ ⟪y, q⟫ + δ * ‖y‖ := by
  have le : ⟪y, p.meet q⟫ ≤ ⟪y, q⟫ := by
    simpa using (CenteredFamily.zero_le y).inner_add_inner_le CenteredFamily.meet_le_right
      hq.exists_le.choose_spec isBalanced_id
  grw [inner_comm, h.inner_le_inner_meet, inner_comm, le]

theorem _root_.ModP.CenteredFamily.LeAlong.norm_le : ‖p‖ ≤ ‖q‖ + δ := by
  have sq_le : ‖p‖ ^ 2 ≤ ‖p‖ * ‖q‖ + δ * ‖p‖ := by
    grw [← inner_self, h.inner_le_add, inner_le_norm_mul_norm]
  nlinarith [h.nonneg, EuclideanCone.norm_nonneg q]

end HeightUpperBound
