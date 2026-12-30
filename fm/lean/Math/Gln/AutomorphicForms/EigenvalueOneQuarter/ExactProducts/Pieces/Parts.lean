import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Selection.ConvexDegreeLimits
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.ConvexInvariant
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.LogVolume
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.ChernoffConstant

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

theorem tendstoDegree_piece (s : Bool) :
    TendstoDegree (fun m => sideVol hf s (evenSiteLattice hf S m)) (hyperfilter ℕ) (piece hf S s) :=
  fun _ _ _ _ _ hv p => tendsto_piece hf S s hv p

theorem piece_one [DecidableEq κ] (tail : Tail 1 f) (s : Bool) (p : κ → ProfileWithHeight) :
    piece hf S s (1 : Matrix κ κ O) p = mass S s * ∑ i, (p i).2 := by
  rw [Finset.mul_sum]
  exact tendsto_nhds_unique (tendsto_piece hf S s surjective_one p)
    ((tendsto_finsetSum _ fun i _ => tendsto_val_side hf S tail s (p i)).congr
      fun _ => (sideVol_one ..).symm)

theorem tendsto_pairDegree_piece (s : Bool) (p q : ProfileWithHeight) :
    Tendsto (fun m => val (side hf s (evenSiteLattice hf S m) p ⊔ side hf s (evenSiteLattice hf S m) q) -
      val (side hf s (evenSiteLattice hf S m) 0)) (hyperfilter ℕ) (𝓝 (pairDegree (piece hf S s) p q)) :=
  ((tendstoDegree_piece hf S s).tendsto_pairDegree p q).congr fun _ => pairDegree_sideVol ..

open Label in
theorem isConvexDegree_part (tail : Tail 1 f) (s : Bool) (pos : 0 < mass S s) :
    IsConvexDegree (part hf S s) := by
  have h := (tendstoDegree_piece hf S s).isLogVolume
    (.of_forall fun m => isLogVolume_sideVol hf s _)
  refine
    { mul_mul_le := fun l _ θ _ _ hθ eq hv hv' =>
        div_le_div_of_nonneg_right (h.mul_mul_le l θ hθ eq hv hv') pos.le
      add_le := fun u _ a a' hv hv' =>
        (add_div ..).ge.trans (div_le_div_of_nonneg_right (h.add_le u a a' hv hv') pos.le)
      fromBlocks_eq := fun a a' hv hv' =>
        (congrArg (· / mass S s) (h.fromBlocks_eq a a' hv hv')).trans (add_div ..)
      one := fun p => ?_
      invariant := fun g _ _ _ _ _ hv p => congrArg (· / mass S s) (piece_smul hf S tail s g hv p)
      convexOn := fun hv g => ?_ }
  · rw [part, piece_one hf S tail, mul_div_cancel_left₀ _ pos.ne']
  · simpa only [part, div_eq_inv_mul, smul_eq_mul] using
      (convexOn_piece hf S tail s hv g).smul (inv_pos.2 pos).le

theorem tail_part (tail : Tail 1 f) (pos : ∀ s, 0 < mass S s) (s : Bool) :
    Tail 1 (part hf S s) := by
  refine tail_one_of_tail (C := card ι / mass S s) (isConvexDegree_part hf S tail s (pos s))
    fun g a => ?_
  have nonneg (s) : 0 ≤ pairDegree (piece hf S s) (frame g a) 0 :=
    ge_of_tendsto' (tendsto_pairDegree_piece hf S s ..) fun _ =>
      sub_nonneg.2 (val_mono le_sup_right)
  have sum : pairDegree (piece hf S true) (frame g a) 0 + pairDegree (piece hf S false) _ 0 ≤
      card ι * pairDegree f (frame g a) 0 :=
    piece_add_piece_le hf S (bordered_mulVec_surjective _) _
  have bound := mul_le_mul_of_nonneg_left ((tail g a).trans_eq (one_mul _)) (card ι).cast_nonneg
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (?_ : pairDegree (piece hf S s) _ 0 ≤ _) (pos s).le
  cases s <;> linarith [nonneg true, nonneg false]

theorem hasOrderGE_part (s : Bool) {a e} (order : HasOrderGE f a e) :
    HasOrderGE (part hf S s) a e :=
  congrArg (· / mass S s) ((tendstoDegree_piece hf S s).hasOrderGE
    (.of_forall fun _ => hasOrderGE_sideVol hf s _ order))

end ExactProducts
