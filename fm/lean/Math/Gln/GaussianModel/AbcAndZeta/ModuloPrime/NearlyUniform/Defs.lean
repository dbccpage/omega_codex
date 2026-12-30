import Gln.GaussianModel.AbcAndZeta.ModuloPrime.NearlyUniform.Extension
later_mathlib

open Function Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] {Γ Δ Θ Θ' : Type} [Finite Γ] [AddCommGroup Γ] [Finite Δ] [AddCommGroup Δ]
  [Finite Θ] [Nonempty Θ] [Finite Θ'] [Nonempty Θ'] {x v : CenteredFamily X Γ}
      {x' : CenteredFamily X Δ}
  {ψ ψ' : Θ → Γ} {y z : CenteredFamily X Θ} {δ δ' η : ℝ}

variable (v ψ δ) in
def NearlyUniform : Prop := ∀ ⦃z⦄, LeAlong ψ v z → ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 + δ

theorem nearlyUniform_id [v.IsSelfAbsorbing] : v.NearlyUniform id 0 :=
  fun _ le => by simpa using norm_sq_le le

theorem nearlyUniform_comp_iff {π : Θ' → Θ} (hπ : IsBalanced π) :
    v.NearlyUniform (ψ ∘ π) δ ↔ v.NearlyUniform ψ δ := by
  refine ⟨fun h z le => by simpa using h (le.comap_right hπ), fun h z le => ?_⟩
  grw [h (le.map_right (hπ := hπ)), map, IsConeEmbedding.norm_nearest_le]
  exact EuclideanCone.norm_nonneg _

namespace NearlyUniform

variable (h : v.NearlyUniform ψ δ)
include h

theorem mono (le : δ ≤ δ') : v.NearlyUniform ψ δ' := fun _ hz => by grw [h hz, le]

variable [hv : v.IsSelfAbsorbing]

theorem norm_sq_le_of_dist_le (absorbs : LeAlong ψ v z) (near : dist z y ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) := by
  obtain ⟨u, hu, le_z, le_v⟩ : ∃ u, LeAlong ψ v u ∧ ‖u‖ ≤ ‖z‖ ∧ ‖u‖ ≤ ‖v‖ :=
    (le_total ‖z‖ ‖v‖).elim (⟨z, absorbs, le_rfl, ·⟩) fun le =>
      ⟨_, leAlong_joinAlong_left, norm_joinAlong_zero_le.trans le, norm_joinAlong_zero_le⟩
  have le_y : ‖u‖ ≤ η + ‖y‖ := by grw [le_z, ← near, norm_def, norm_def, dist_triangle z y]
  nlinarith [h hu, EuclideanCone.norm_nonneg u, dist_nonneg.trans near, sq_nonneg (‖u‖ - ‖y‖)]

theorem norm_sq_le_of_leAlong (absorbs : LeAlong ψ x y) (near : dist v x ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) :=
  have close : dist (v.joinAlong y ψ) y ≤ dist v x :=
    le_of_sq_le_sq (by simpa using absorbs.dist_joinAlong_sq_le v y) dist_nonneg
  h.norm_sq_le_of_dist_le leAlong_joinAlong_left (close.trans near)

theorem of_leAlong_sub (absorbs : LeAlong (ψ - ψ') v z) (le : ‖z‖ ≤ η) :
    v.NearlyUniform ψ' (δ + 2 * η * ‖v‖) := fun y hy =>
  have sum : LeAlong ψ v (z ∔ y) := by
    simpa using (absorbs.coneAdd_right y).add (hy.coneAdd_left z)
  h.norm_sq_le_of_dist_le sum (by rwa [dist_coneAdd_self])

variable {κ : Θ' → Γ} {y : CenteredFamily X (Θ × Θ')}

theorem norm_sq_le_dist_sq (absorbs : LeAlong (fun q => ψ q.1 + κ q.2) v y)
    (w : CenteredFamily X Θ') :
    ‖v‖ ^ 2 ≤ dist y (prod 0 w) ^ 2 + δ := by
  obtain ⟨ϱ, bounded⟩ := hv.exists_le
  let f : CenteredFamily X (Θ × Θ') := prod 0 (ϱ • 1)
  have noise : LeAlong (κ ∘ Prod.snd) v f := (leAlong_smul_one bounded κ).prod_snd
  have both : LeAlong (ψ ∘ Prod.fst) v (y ∔ f) :=
    ((absorbs.coneAdd_right f).sub (noise.coneAdd_left y)).congr (by simp)
  have short := calc ‖(y ∔ f).mapFst‖
    _ = dist (y ∔ f).mapFst (prod 0 w ∔ f).mapFst := by
        rw [prod_add_prod, mapFst_prod, coneAdd_zero, norm_def]
    _ ≤ dist y (prod 0 w) := by grw [dist_map_le, dist_coneAdd_right_le]
  grw [h (z := (y ∔ f).mapFst) both.map_right, short]
  exact EuclideanCone.norm_nonneg _

theorem add (κ : Θ' → Γ) :
    v.NearlyUniform (fun q : Θ × Θ' => ψ q.1 + κ q.2) δ := fun _ absorbs => by
  simpa [prod, norm_def] using h.norm_sq_le_dist_sq absorbs 0

theorem norm_sq_add_le {φ : Θ' → Δ} (h' : x'.NearlyUniform φ δ')
    (first : LeAlong (φ ∘ Prod.snd) x' y) (second : LeAlong (fun q => ψ q.1 + κ q.2) v y) :
    ‖x'‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ' + δ) := by
  let w := y.map _ isBalanced_snd
  have pythagoras_sum_of_orthogonal : dist y (prod 0 w) ^ 2 + ‖w‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [prod, norm_def] using! (isConeEmbedding_comap _ isBalanced_snd).dist_sq_add_le y 0
  linarith [h' (z := w) first.map_right, h.norm_sq_le_dist_sq second w]

end NearlyUniform

end ModP.CenteredFamily
