import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.TruncatedLattices

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

theorem abs_relativeLogVolume_sub_le {P : PlaceModule O} (s : Bool) (Z : P.Sub ι) {v : Matrix ρ κ O}
    (_hv : v.mulVec.Surjective) (A A' : κ → P.Sub Unit) :
    |relativeLogVolume s Z v A - relativeLogVolume s Z v A'| ≤ card ι * ∑ i, dist (A i) (A' i) := by
  have sub : relativeLogVolume s Z v A - relativeLogVolume s Z v A' = val (arr s Z v A) - val (arr s Z v A') := by
    rw [relativeLogVolume, relativeLogVolume]
    ring
  rw [sub, Finset.mul_sum]
  exact (abs_val_sub_val_le ..).trans <| (dist_img_le ..).trans <| (dist_colPi_le ..).trans <|
    Finset.sum_le_sum fun i _ => (dist_op_le ..).trans (dist_pow_le ..)

private theorem relVal_frame_le (tail : Tail 1 f) (g a b) :
    relVal (hf.lattice (frame g a)) (hf.lattice (frame g b)) ≤ laplace (a - b) := by
  have le := tail g (a - b)
  have height : (frame g b).2 = b.2 := rfl
  rw [relVal_eq_val_sup_sub, hf.val_lattice_sup_lattice, pairDegree_frame hf, hf.val_lattice,
    height]
  linarith

private theorem tendsto_exp_sub (x : ℝ) : Tendsto (fun c : ℕ => Real.exp (x - c)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| tendsto_atBot_add_const_left _ x
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

theorem tendsto_clamp (tail : Tail 1 f) (p : ProfileWithHeight) :
    Tendsto (fun c : ℕ => clamp c (hf.lattice p)) atTop (𝓝 (hf.lattice p)) := by
  obtain ⟨g, a, rfl⟩ := exists_frame p
  have ball (φ : ℝ) : hf.place.ball φ Unit = hf.lattice (frame g (0, -φ)) := by
    rw [frame_zero, hf.lattice_zero_neg]
  have limit := (tendsto_exp_sub (-a.2 + siteVariance (-a.1) / 2)).add
    (tendsto_exp_sub (a.2 + siteVariance a.1 / 2))
  rw [add_zero] at limit
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) limit)
  rw [dist_eq_relVal_add_relVal]
  refine add_le_add ?_ ?_
  · rw [clamp, sup_comm, relVal_sup_eq_of_le inf_le_right, ball]
    refine (relVal_frame_le hf tail ..).trans_eq ?_
    simp only [laplace, Prod.fst_sub, Prod.snd_sub, zero_sub]
    congr 1
    ring
  · refine (relVal_mono le_rfl le_sup_left).trans ?_
    rw [relVal_inf_eq_of_le le_rfl, ball]
    refine (relVal_frame_le hf tail ..).trans_eq ?_
    simp only [laplace, Prod.fst_sub, Prod.snd_sub, sub_zero]
    congr 1
    ring

private theorem tendsto_error (tail : Tail 1 f) (p : κ → ProfileWithHeight) :
    Tendsto (fun c : ℕ => (card ι : ℝ) * ∑ i, dist (clamp c (cp hf 1 (hf.lattice (p i))))
      (cp hf 1 (hf.lattice (p i)))) atTop (𝓝 0) := by
  have each (i) : Tendsto (fun c : ℕ => dist (clamp c (cp hf 1 (hf.lattice (p i))))
      (cp hf 1 (hf.lattice (p i)))) atTop (𝓝 0) := by
    rw [copy_lattice]
    exact tendsto_iff_dist_tendsto_zero.1 (tendsto_clamp hf tail _)
  simpa using (tendsto_finsetSum Finset.univ fun i _ => each i).const_mul (card ι : ℝ)

theorem tendsto_relativeLogVolume_clamp (tail : Tail 1 f) (s : Bool) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) {m : ℕ → ℕ} (le : ∀ c, c ≤ m c) :
    Tendsto (fun c : ℕ => relativeLogVolume s (evenSiteLattice hf S (m c)) v fun i => clamp c (cp hf 1 (hf.lattice (p i))))
      atTop (𝓝 (piece hf S s v p)) := by
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) (tendsto_error (ι := ι) hf tail p))
  have const {M : ℕ} (hM : c ≤ M) :
      (relativeLogVolume s (evenSiteLattice hf S M) v fun i => clamp c (cp hf 1 (hf.lattice (p i)))) =
        relativeLogVolume s (evenSiteLattice hf S c) v fun i => clamp c (cp hf 1 (hf.lattice (p i))) := by
    rw [← relativeLogVolume_clamp s _ hv fun i => clamp_mem_Icc c _, clamp_rayLattice hf S hM]
  refine le_of_tendsto (tendsto_const_nhds.dist (tendsto_piece hf S s hv p)) ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop c)] with M hM
  rw [const (le c), ← const hM, sideVol_eq_relativeLogVolume, Real.dist_eq]
  exact abs_relativeLogVolume_sub_le s _ hv ..

theorem tendsto_sideVol_atTop (tail : Tail 1 f) (s : Bool) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) :
    Tendsto (fun m => sideVol hf s (evenSiteLattice hf S m) v p) atTop (𝓝 (piece hf S s v p)) := by
  refine (tendsto_relativeLogVolume_clamp hf S tail s hv p (m := id) fun _ => le_rfl).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) (tendsto_error (ι := ι) hf tail p))
  rw [sideVol_eq_relativeLogVolume, Real.dist_eq]
  exact abs_relativeLogVolume_sub_le s _ hv ..

end ExactProducts
