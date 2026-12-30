import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.LogVolumes
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.BoundedRays
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.DepthLimit

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {X : Family K}

theorem Family.Tame.tameLe_abs_val_sub_le (tame : X.Tame) (𝔭) {I : Type}
    {A : I → X.thin.place.Sub ι} {B : I → ∀ 𝔭, (X.convex 𝔭).place.Sub ι}
    (h : Bdd X.locs fun i => X.tup (A i) (B i)) :
    ∃ C : ℝ, ∀ i, |val (A i) - val (B i 𝔭)| ≤ C := by
  obtain ⟨C₀, h₀, H⟩ := tame.near_val
  obtain ⟨C, hC, hF⟩ := h
  have pos := HeightOneSpectrum.normalizedLogNorm_pos 𝔭
  have log : 0 ≤ ∑ _i : ι, Real.log (C + 1) :=
    Finset.sum_nonneg fun _ _ => Real.log_nonneg (by linarith)
  refine ⟨(C₀ * C + ∑ _i : ι, Real.log (C + 1)) / 𝔭.normalizedLogNorm, fun i => ?_⟩
  obtain ⟨lo, hi⟩ := H {𝔭} (hF i)
  rw [Finset.sum_singleton] at lo hi
  rw [le_div_iff₀' pos, ← abs_of_pos pos, ← abs_mul, abs_le]
  constructor <;> linarith

variable (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι)

theorem Family.Tame.dim_rayAt (tame : X.Tame) (𝔭) : dim (X.rayAt 𝔭 w) = dim (X.ray w) := by
  have bdd : Bdd X.locs fun m : ℕ => X.tup (evenSiteLattice X.thin.toIsConvexDegree (X.ray w) m)
      fun 𝔭 => evenSiteLattice (X.convex 𝔭) (X.rayAt 𝔭 w) m :=
    ((rayBdd_eval X.locs w).bounded_evenSiteLattice id).congr fun m v => by
      cases v
      · exact congrArg (evenSiteLattice X.thin.toIsConvexDegree (X.ray w)) (one_mul m)
      · exact congrArg (evenSiteLattice (X.convex _) (X.rayAt _ w)) (one_mul m)
  obtain ⟨C, hC⟩ := tame.tameLe_abs_val_sub_le 𝔭 bdd
  by_contra ne
  have pos : 0 < |dim (X.ray w) - dim (X.rayAt 𝔭 w)| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ne))
  obtain ⟨m, hm⟩ := exists_nat_gt (C / |dim (X.ray w) - dim (X.rayAt 𝔭 w)|)
  have le := hC m
  rw [logVolume_rayLattice, logVolume_rayLattice] at le
  have eq : dim (X.ray w) * m - (card ι - dim (X.ray w)) * m -
      (dim (X.rayAt 𝔭 w) * m - (card ι - dim (X.rayAt 𝔭 w)) * m) =
      (2 * m) * (dim (X.ray w) - dim (X.rayAt 𝔭 w)) := by ring
  rw [eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m)] at le
  rw [div_lt_iff₀ pos] at hm
  have : (0 : ℝ) ≤ m * |dim (X.ray w) - dim (X.rayAt 𝔭 w)| := by positivity
  linarith

theorem Family.Tame.piece_le_add (tame : X.Tame) (s : Bool) (𝔭) {v : Matrix ρ κ (𝓞 K)}
    (hv : v.mulVec.Surjective) : ∃ C : ℝ, ∀ p,
    piece (X.convex 𝔭) (X.rayAt 𝔭 w) s (v.mapAlgebraMap _) p ≤
      piece X.thin.toIsConvexDegree (X.ray w) s (v.mapAlgebraMap K) p + C := by
  have one (p : ProfileWithHeight) : ((0 + 1 : ℕ) : ℝ≥0) • p = p := by simp
  have bdd : Bdd X.locs fun q : ℕ × (κ → ProfileWithHeight) => X.tup
      (img (onRows ι (v.mapAlgebraMap K)) (colPi fun i =>
        side X.thin.toIsConvexDegree s (evenSiteLattice X.thin.toIsConvexDegree (X.ray w) q.1) (q.2 i)))
      fun 𝔭 => img (onRows ι (v.mapAlgebraMap _)) (colPi fun i =>
        side (X.convex 𝔭) s (evenSiteLattice (X.convex 𝔭) (X.rayAt 𝔭 w) q.1) (q.2 i)) :=
    ((Bdd.pi ((Equiv.sigmaEquivProd κ ι).trans (.prodComm κ ι)) fun i =>
      (rayBdd_eval X.locs w).side s (fun q : ℕ × (κ → ProfileWithHeight) => q.1) fun q => q.2 i).img
        (onRows_surjective hv)).congr fun q u => by
      cases u
      · exact congrArg₂ img (onRows_map _ v) (congrArg colPi (funext fun i =>
          congrArg₂ (side X.thin.toIsConvexDegree s)
            (congrArg (evenSiteLattice X.thin.toIsConvexDegree (X.ray w)) (one_mul q.1)) (one _)))
      · exact congrArg₂ img (onRows_map _ v) (congrArg colPi (funext fun i =>
          congrArg₂ (side (X.convex _) s)
            (congrArg (evenSiteLattice (X.convex _) (X.rayAt _ w)) (one_mul q.1)) (one _)))
  obtain ⟨C, hC⟩ := tame.tameLe_abs_val_sub_le 𝔭 bdd
  refine ⟨C, fun p => le_of_tendsto_of_tendsto'
    (tendsto_piece _ _ s (mulVec_surjective_map _ hv) p)
    ((tendsto_piece _ _ s (mulVec_surjective_map _ hv) p).add_const C) fun m => ?_⟩
  have le := (abs_le.1 (hC (m, p))).1
  simp only [sideVol, side_zero, logVolume_op_rayLattice_ball_zero, tame.dim_rayAt w 𝔭]
  linarith

end ExactProducts
