import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Centring

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

variable (ι) in
def oddBox (p : κ → ProfileWithHeight) : hf.place.Sub (ι × κ) :=
  Sub.box fun k => cp hf 1 (hf.lattice (p k.2))

theorem colPi_side_eq_oddBox (s : Bool) (Z : hf.place.Sub ι) (p : κ → ProfileWithHeight) :
    (colPi fun i => side hf s Z (p i)) = op s (cols κ Z) (oddBox ι hf p) :=
  (colPi_op s Z fun j => cp hf 1 (hf.lattice (p j))).trans (congrArg _ (rows_box _))

theorem copy_cols_comm (a : Fin 2) (A : hf.place.Sub ι) : cp hf a (cols κ A) = cols κ (cp hf a A) :=
  (hf.action.hom (.copy a)).isLax.map_pi ..

theorem val_img_inf_mem_Icc {P : PlaceModule O} {t : Matrix ρ μ O} (ht : t.mulVec.Surjective)
    {C : P.Sub μ} {φ : ℝ} (le : P.ball φ μ ≤ C) (X : P.Sub μ) :
    val (X ⊔ C.infComap t (P.ball φ ρ)) - val (C ⊔ X) - val (img t (C ⊓ X)) +
      (val C + val (P.ball φ ρ) - val (C.infComap t (P.ball φ ρ))) ∈
        Set.Icc 0 (relVal (P.ball φ μ) X) := by
  have meet : (C ⊓ X).infComap t (P.ball φ ρ) = X ⊓ C.infComap t (P.ball φ ρ) := by
    ext x
    simp only [Sub.mem_infComap, Sub.mem_inf]
    tauto
  have first := val_mapSup_add_val_infComap (C ⊓ X) t (P.ball φ ρ)
  rw [meet, ← img_sup ht, sup_comm] at first
  have second := val_sup_add_val_inf C X
  have third := val_sup_add_val_inf X (C.infComap t (P.ball φ ρ))
  have bound := relVal_img_le t (P.ball φ μ) (C ⊓ X)
  rw [img_ball ht, relVal_eq_val_sup_sub] at bound
  have same : relVal (P.ball φ μ) (C ⊓ X) = relVal (P.ball φ μ) X := by
    rw [inf_comm, relVal_inf_eq_of_le le]
  have nonneg := val_mono (le_sup_right : img t (C ⊓ X) ≤ P.ball φ ρ ⊔ img t (C ⊓ X))
  constructor <;> linarith

theorem tendsto_relVal_ball_lattice (tail : Tail 1 f) (q : ProfileWithHeight) :
    Tendsto (fun m : ℕ => relVal (hf.place.ball m Unit) (hf.lattice q)) atTop (𝓝 0) := by
  obtain ⟨g, a, rfl⟩ := exists_frame q
  have limit : Tendsto (fun m : ℕ => Real.exp (-(m : ℝ) + (-a.2 + siteVariance (0 - a.1) / 2)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero (fun _ => relVal_nonneg ..) (fun m => ?_) limit
  rw [relVal_eq_val_sup_sub, ← hf.lattice_zero_neg, hf.val_lattice_sup_lattice, hf.val_lattice,
    ← frame_zero g, pairDegree_frame hf]
  refine (add_sub_cancel_right _ a.2).trans_le ((tail g _).trans_eq ?_)
  rw [one_mul, laplace, ← add_assoc, ← sub_eq_add_neg]
  rfl

theorem tendsto_relVal_ball_oddBox (tail : Tail 1 f) (p : κ → ProfileWithHeight) :
    Tendsto (fun m : ℕ => relVal (hf.place.ball m (ι × κ)) (oddBox ι hf p)) atTop (𝓝 0) := by
  have limit := tendsto_finsetSum Finset.univ fun (k : ι × κ) _ =>
    tendsto_relVal_ball_lattice hf tail (Symmetry.copy 1 • (p k.2).1, (p k.2).2)
  rw [Finset.sum_const_zero] at limit
  refine squeeze_zero (fun _ => relVal_nonneg ..) (fun m => ?_) limit
  simp only [← copy_lattice]
  rw [ball_eq_box (ι := ι × κ)]
  exact relVal_pi_le ..

theorem exists_tendsto_piece (tail : Tail 1 f) (s : Bool) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) :
    ∃ (ν : Type) (_ : Fintype ν) (t : Matrix ν (ι × κ) O) (A : ℕ → hf.place.Sub ν) (c : ℕ → ℝ)
      (θ : ℝ), ∀ p, Tendsto (fun m => val ((oddBox ι hf p).mapSup t (cp hf 0 (A m))) - c m)
        (hyperfilter ℕ) (𝓝 (piece hf S s v p + ∑ i, θ * (p i).2)) := by
  classical
  let A (m : ℕ) := twist (-(m : ℝ)) (S.1 (2 * m))
  cases s
  · let B (m : ℕ) := hf.place.ball m (ι × ρ)
    let C (m : ℕ) := cols κ (evenSiteLattice hf S m)
    let t := onRows ι v
    refine ⟨ι × κ, inferInstance, 1, fun m => (cols κ (A m)).infComap t (B m), fun m =>
      card ρ * val (side hf false (evenSiteLattice hf S m) 0) + ∑ _i : κ, val (side hf true (evenSiteLattice hf S m) 0) -
        (val (C m) + val (B m) - val ((C m).infComap t (B m))), mass S true, fun p => ?_⟩
    have moved (m) : cp hf 0 ((cols κ (A m)).infComap t (B m)) = (C m).infComap t (B m) := by
      refine ((hf.action.hom (.copy 0)).app_infComap ..).trans ?_
      exact congrArg₂ (Sub.infComap · t ·)
        ((copy_cols_comm hf 0 _).trans (congrArg _ (rayLattice_eq_copy_twist hf S m).symm)) (copy_ball hf 0 _)
    have le (m : ℕ) : hf.place.ball m (ι × κ) ≤ C m :=
      (cols_ball _).symm.trans_le (Sub.pi_mono fun _ => ball_le_rayLattice hf S m)
    have near (m) := val_img_inf_mem_Icc (onRows_surjective (ι := ι) hv) (le m) (oddBox ι hf p)
    have error := (squeeze_zero (fun m => (near m).1) (fun m => (near m).2)
      (tendsto_relVal_ball_oddBox hf tail p)).mono_left Nat.hyperfilter_le_atTop
    have linear := tendsto_finsetSum Finset.univ fun i _ => tendsto_val_side hf S tail true (p i)
    have sum := ((tendsto_piece hf S false hv p).add linear).add error
    rw [add_zero] at sum
    refine sum.congr fun m => ?_
    have join : val (C m ⊔ oddBox ι hf p) = ∑ i, val (side hf true (evenSiteLattice hf S m) (p i)) :=
      (congrArg val (colPi_side_eq_oddBox hf true _ p)).symm.trans (val_colPi _)
    have meet : sideVol hf false (evenSiteLattice hf S m) v p =
        val (img t (C m ⊓ oddBox ι hf p)) - card ρ * val (side hf false (evenSiteLattice hf S m) 0) :=
      congrArg (fun X => val (img t X) - _) (colPi_side_eq_oddBox hf false _ p)
    rw [moved, Sub.mapSup_one, Finset.sum_sub_distrib, meet, join]
    ring
  · refine ⟨ι × ρ, inferInstance, onRows ι v, fun m => cols ρ (A m),
      fun m => card ρ * val (side hf true (evenSiteLattice hf S m) 0), 0, fun p => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    refine (tendsto_piece hf S true hv p).congr fun m => congrArg (val · - _) ?_
    refine (congrArg _ (colPi_op true _ fun j => cp hf 1 (hf.lattice (p j)))).trans ?_
    refine (img_cols_sup_rows' hv _ _).trans ?_
    rw [rows_box, copy_cols_comm, rayLattice_eq_copy_twist]
    rfl

theorem convexOn_piece (tail : Tail 1 f) (s : Bool) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (g : κ → LocalPerm) : ConvexOn ℝ .univ (piece hf S s v <| frames g ·) := by
  obtain ⟨ν, _, t, A, c, θ, limit⟩ := exists_tendsto_piece hf S tail s hv
  refine ⟨convex_univ, fun x hx y hy a b ha hb sum => ?_⟩
  have key := le_of_tendsto_of_tendsto' (limit (frames g (a • x + b • y)))
    (((limit (frames g x)).const_mul a).add ((limit (frames g y)).const_mul b)) fun m => by
      have convex := (convexOn_val_mapSup_copy hf (A m) t Prod.snd g).2 hx hy ha hb sum
      have const : a * c m + b * c m = c m := by rw [← add_mul, sum, one_mul]
      simp only [smul_eq_mul] at convex
      simp only [oddBox]
      linarith
  have linear : ∑ i, θ * (frames g (a • x + b • y) i).2 =
      a * ∑ i, θ * (frames g x i).2 + b * ∑ i, θ * (frames g y i).2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change θ * (a * (x i).2 + b * (y i).2) = a * (θ * (x i).2) + b * (θ * (y i).2)
    ring
  simp only [smul_eq_mul]
  linarith

theorem piece_smul (tail : Tail 1 f) (s : Bool) (g : Symmetry) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) :
    piece hf S s v (Prod.map (g • ·) id ∘ p) = piece hf S s v p := by
  obtain ⟨ν, _, t, A, c, θ, limit⟩ := exists_tendsto_piece hf S tail s hv
  exact add_right_cancel (tendsto_nhds_unique ((limit (Prod.map (g • ·) id ∘ p)).congr fun m =>
    congrArg (· - c m) (val_mapSup_copy_smul hf tail (A m) t g fun k => p k.2)) (limit p))

end ExactProducts
