import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Defs

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

private theorem isRay_copy : IsRay fun n => cp hf 0 (S.1 n) := (hf.action.mapRay S (.copy 0)).2

theorem rayLattice_mem_Icc_ball (m : ℕ) :
    evenSiteLattice hf S m ∈ Set.Icc (hf.place.ball m ι) (hf.place.ball (-(m : ℝ)) ι) := by
  refine ⟨ball_le_rayLattice hf S m, ?_⟩
  have le : twist (-(m : ℝ)) (cp hf 0 (S.1 (2 * m))) ≤ twist (-(m : ℝ)) (hf.place.ball 0 ι) :=
    (hf.place.twistHom _).isLax.monotone ((isRay_copy hf S).mem_Icc (2 * m)).2
  rwa [twist_ball, add_zero] at le

theorem logVolume_rayLattice (m : ℕ) : val (evenSiteLattice hf S m) = dim S * m - (card ι - dim S) * m := by
  rw [evenSiteLattice, val_twist, val_copy₂, val_ray_eq]
  push_cast
  ring

theorem logVolume_rayLattice_sup_ball {m : ℕ} {k : ℤ} (le : |k| ≤ m) :
    val (evenSiteLattice hf S m ⊔ hf.place.ball k ι) = dim S * m - (card ι - dim S) * k := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = m + k := ⟨(m + k).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hn' : (n : ℝ) = m + k := by exact_mod_cast hn
  have ball : hf.place.ball k ι = twist (-(m : ℝ)) (hf.place.ball n ι) := by
    rw [twist_ball, hn', neg_add_cancel_left]
  have sup : cp hf 0 (S.1 (2 * m)) ⊔ hf.place.ball n ι = cp hf 0 (S.1 n) :=
    (isRay_copy hf S).sup_ball (by omega)
  rw [ball, evenSiteLattice, ← twist_sup, sup, val_twist, val_copy₂, val_ray_eq, hn']
  ring

theorem logVolume_rayLattice_inf_ball {m : ℕ} {k : ℤ} (le : |k| ≤ m) :
    val (evenSiteLattice hf S m ⊓ hf.place.ball k ι) = -(dim S * k) - (card ι - dim S) * m := by
  have modular := val_sup_add_val_inf (evenSiteLattice hf S m) (hf.place.ball k ι)
  rw [logVolume_rayLattice_sup_ball hf S le, logVolume_rayLattice, val_ball] at modular
  linarith

theorem clamp_rayLattice {m M : ℕ} (le : m ≤ M) : clamp m (evenSiteLattice hf S M) = evenSiteLattice hf S m := by
  obtain ⟨d, rfl⟩ := exists_add_of_le le
  have eq : layer d (2 * m) (cp hf 0 (S.1 (2 * (m + d)))) = cp hf 0 (S.1 (2 * m)) :=
    (isRay_copy hf S).layer_eq (by omega)
  have h₁ : -(m : ℝ) + -(d : ℝ) = -((m + d : ℕ) : ℝ) := by
    push_cast
    ring
  have h₂ : -(m : ℝ) + ((2 * m : ℕ) : ℝ) = m := by
    push_cast
    ring
  rw [evenSiteLattice, evenSiteLattice, ← eq, layer, twist_sup, twist_inf, twist_ball, twist_ball, ← twist_add, add_zero,
    h₁, h₂, clamp]

theorem logVolume_op_rayLattice_ball_zero (s : Bool) (m : ℕ) :
    val (op s (evenSiteLattice hf S m) (hf.place.ball 0 ι)) = (cond s 0 (-(card ι : ℝ)) + dim S) * m := by
  have le : |(0 : ℤ)| ≤ m := by simp
  have h₁ := logVolume_rayLattice_sup_ball hf S le
  have h₂ := logVolume_rayLattice_inf_ball hf S le
  rw [Int.cast_zero] at h₁ h₂
  cases s
  · simp only [op, cond_false, h₂]
    ring
  · simp only [op, cond_true, h₁]
    ring

theorem sideVol_eq_relativeLogVolume (s : Bool) (Z : hf.place.Sub ι) (v : Matrix ρ κ O) (p : κ → ProfileWithHeight) :
    sideVol hf s Z v p = relativeLogVolume s Z v fun i => cp hf 1 (hf.lattice (p i)) := by
  rw [relativeLogVolume, ← side_zero]
  rfl

section Place

variable {P : PlaceModule O}

theorem clamp_mem_Icc (c : ℕ) (A : P.Sub ι) :
    clamp c A ∈ Set.Icc (P.ball c ι) (P.ball (-(c : ℝ)) ι) :=
  ⟨le_sup_right, sup_le inf_le_left (ball_antitone (neg_le_self c.cast_nonneg))⟩

theorem colPi_ball (c : ℝ) : (colPi fun _ : ρ => P.ball c ι) = P.ball c (ι × ρ) := by
  rw [colPi_const, cols_ball]

theorem img_colPi_mem_Icc {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) {Y Y' : P.Sub ι}
    {E : κ → P.Sub ι} (mem : ∀ i, E i ∈ Set.Icc Y Y') :
    img (onRows ι v) (colPi E) ∈ Set.Icc (colPi fun _ : ρ => Y) (colPi fun _ : ρ => Y') := by
  rw [colPi_const, colPi_const, ← img_cols hv, ← img_cols hv, ← colPi_const, ← colPi_const]
  exact ⟨img_mono _ (Sub.pi_mono fun i => (mem i).1), img_mono _ (Sub.pi_mono fun i => (mem i).2)⟩

end Place

end ExactProducts
