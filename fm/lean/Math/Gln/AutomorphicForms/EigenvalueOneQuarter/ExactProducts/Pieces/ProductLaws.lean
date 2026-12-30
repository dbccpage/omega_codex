import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Proportional

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

theorem cols_inf_cols {M : ValuedModule O} (X Y : M.Sub ι) :
    cols κ X ⊓ cols κ Y = cols κ (X ⊓ Y) := Sub.pi_inf_pi

theorem cols_sup_cols {M : ValuedModule O} (X Y : M.Sub ι) :
    cols κ X ⊔ cols κ Y = cols κ (X ⊔ Y) := Sub.pi_sup_pi

variable (ι) in
theorem rows_copy_mem_Icc {a b : ℝ} {Y : hf.place.Sub κ}
    (hY : Y ∈ Set.Icc (hf.place.ball a κ) (hf.place.ball b κ)) :
    rows ι (cp hf 1 Y) ∈ Set.Icc (hf.place.ball a (ι × κ)) (hf.place.ball b (ι × κ)) := by
  rw [← rows_ball, ← rows_ball, ← copy_ball hf 1 a, ← copy_ball hf 1 b]
  exact ⟨Sub.pi_mono fun _ => (hf.action.hom _).isLax.monotone hY.1,
    Sub.pi_mono fun _ => (hf.action.hom _).isLax.monotone hY.2⟩

theorem tendsto_val_inf_div {P : PlaceModule O} (A B : P.genericFibre.Sub ι) :
    Tendsto (fun m : ℕ => val (A.1 m ⊓ B.1 m) / m) atTop (𝓝 (dim (A ⊓ B) - card ι)) := by
  classical
  simp only [← Sub.infComap_one]
  convert A.2.tendsto_val_infComap_div 1 B.2 using 2
  exact add_sub_cancel_right ..

theorem rayLaw_of_length (length : ∀ {κ : Type} [Fintype κ] (n : ℕ),
    ∀ Y ∈ Set.Icc (hf.place.ball n κ) (hf.place.ball 0 κ),
      val (meet hf.action.hom (S.1 n) Y) + n * (card ι * card κ) = dim S * (val Y + n * card κ)) :
    RayLaw hf S := by
  refine ⟨length, fun {κ} _ T => ?_⟩
  let A := cols κ ((hf.action.genericFibre (.copy 0)).app S)
  let B := rows ι ((hf.action.genericFibre (.copy 1)).app T)
  have member (m : ℕ) : A.1 m ⊓ B.1 m = meet hf.action.hom (S.1 m) (T.1 m) :=
    congrArg₂ (· ⊓ ·) ((isLax_ray m).map_pi ..) ((isLax_ray m).map_pi ..)
  have value (m : ℕ) (ne : m ≠ 0) :
      val (A.1 m ⊓ B.1 m) / m = dim S * dim T - card ι * card κ := by
    rw [member, eq_sub_of_add_eq (length m _ (T.2.mem_Icc m)), val_ray_eq]
    field_simp
    ring
  have limit := tendsto_nhds_unique (tendsto_val_inf_div A B)
    (tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono value))
  rw [Fintype.card_prod, Nat.cast_mul, sub_left_inj] at limit
  exact limit

theorem rayLaw_of_piece_eq (eq : ∀ (s : Bool) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p, piece hf S s v p = mass S s * f v p) :
    RayLaw hf S := by
  refine rayLaw_of_length hf S fun {κ} _ n Y hY => ?_
  obtain ⟨lower, upper⟩ := rows_copy_mem_Icc ι hf hY
  set R := rows ι (cp hf 1 Y)
  have constant (m : ℕ) (le : n ≤ m) : val (cols κ (evenSiteLattice hf S m) ⊓ R) -
      card κ * val (side hf false (evenSiteLattice hf S m) 0) =
        val (cols κ (cp hf 0 (S.1 n)) ⊓ R) - card κ * val (S.1 n) := by
    have zero : side hf false (evenSiteLattice hf S m) 0 = cp hf 0 (S.1 m) :=
      (side_zero ..).trans (rayLattice_inf_ball ..)
    have inf : cols κ (evenSiteLattice hf S m) ⊓ R = cols κ (cp hf 0 (S.1 m)) ⊓ R := by
      rw [← rayLattice_inf_ball, ← cols_inf_cols, cols_ball, inf_assoc, inf_of_le_right upper]
    have sup : cols κ (cp hf 0 (S.1 m)) ⊔ R = cols κ (cp hf 0 (S.1 n)) ⊔ R := by
      rw [← S.2.sup_ball le, cp, cp, Hom.app_sup, hf.action.app_ball, ← cols_sup_cols, cols_ball,
        sup_assoc, sup_of_le_right lower]
    have first := val_sup_add_val_inf (cols κ (cp hf 0 (S.1 m))) R
    have second := val_sup_add_val_inf (cols κ (cp hf 0 (S.1 n))) R
    rw [val_cols, val_copy₂] at second
    rw [sup, val_cols] at first
    rw [zero, inf]
    linarith
  have limit := tendsto_nhds_unique_of_eventuallyEq (tendsto_val_cross hf S eq Y)
    tendsto_const_nhds
    (((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono constant)
  rw [val_ray_eq] at limit
  change val (cols κ (cp hf 0 (S.1 n)) ⊓ R) + _ = _
  linarith

theorem rayLaw_of_mass_nonpos (s : Bool) (zero : mass S s ≤ 0) : RayLaw hf S := by
  refine rayLaw_of_length hf S fun {κ} _ n Y hY => ?_
  obtain ⟨lower, upper⟩ := rows_copy_mem_Icc ι hf hY
  have eq := zero.antisymm (mass_nonneg hf S s)
  change val (cols κ (cp hf 0 (S.1 n)) ⊓ rows ι (cp hf 1 Y)) + _ = _
  cases s
  · replace eq : dim S = 0 := eq
    have member : hf.place.ball n ι = S.1 n :=
      eq_of_le_of_val_le (S.2.mem_Icc n).1 (by simp [val_ray_eq, val_ball, eq])
    rw [← member, copy_ball, cols_ball, inf_of_le_left lower, val_ball, eq]
    simp
  · replace eq : dim S = card ι := (sub_eq_zero.1 eq).symm
    have member : S.1 n = hf.place.ball 0 ι :=
      eq_of_le_of_val_le (S.2.mem_Icc n).2 (by simp [val_ray_eq, val_ball, eq])
    rw [member, copy_ball, cols_ball, inf_of_le_right upper, val_rows, val_copy₂, eq]
    ring

end ExactProducts
