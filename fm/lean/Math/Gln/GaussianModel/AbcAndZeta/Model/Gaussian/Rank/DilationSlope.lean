import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.Defs
import Gln.ForMathlib.Analysis.RealVariable.FilterMean

open Finset Matrix Filter Topology Discrete ValuedModule Gaussian.Label
open scoped NNReal

noncomputable section

namespace Gaussian

variable {O ρ κ ρ' κ' : Type} [CommRing O] [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

namespace GaussianRank

section Rate

variable (N : GaussianRank O) (t : ℝ≥0) (v : Matrix ρ κ O)
    (p : κ → PartitionProfile × ℝ) (v' : Matrix ρ' κ' O)
  (p' : κ' → PartitionProfile × ℝ) (g : κ → LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ)

theorem rank_zero_one [DecidableEq κ] :
    N.rank 0 (frames g a) (1 : Matrix κ κ O) = ∑ i, laplace (a i) := by
  simpa using N.rank_one g 0 a

theorem rank_zero_le : N.rank 0 (frames g a) v ≤ ∑ i, laplace (a i) := by
  classical
  simpa [← N.rank_zero_one g] using!
    N.rank_mul_mul_le (b := 0) 1 (p := v) .const (.one (a := frames g a))

theorem dilationSlope_rotate (a) :
    (N.rotate a).dilationSlope t v p = N.dilationSlope t v (Prod.map (.rotate a) id ∘ p) :=
  congrArg₂ (fun b a => (N.rank b a v - _) / _)
    (funext fun _ => Prod.ext (PartitionProfile.rotate_zero a) rfl)
    (funext fun _ => Prod.ext (PartitionProfile.nnreal_smul_rotate ..).symm rfl)

theorem dilationSlope_localPerm_smul (g : LocalPerm) :
    N.dilationSlope t v (Prod.map (g • ·) id ∘ p) = N.dilationSlope t v p := by
  simpa [dilationSlope, Function.comp_def, Prod.map, PartitionProfile.localPerm_nnreal_smul_comm,
    PartitionProfile.smul_zero] using!
    congr(($(N.rank_localPerm_smul g 0 (t • p) v) - Fintype.card ρ) / t)

theorem dilationSlope_fromBlocks : N.dilationSlope t (fromBlocks v 0 0 v')
    (Sum.elim p p') = N.dilationSlope t v p + N.dilationSlope t v' p' := by
  simp only [dilationSlope, ← add_div, ← add_sub_add_comm, ← N.rank_fromBlocks_zero_zero]
  congr! <;> simp [funext_iff]

theorem le_dilationSlope_fromBlocks (u) :
    N.dilationSlope t v p + N.dilationSlope t v' p' ≤ N.dilationSlope t (fromBlocks v u 0 v')
    (Sum.elim p p') := by
  simp only [dilationSlope, ← add_div, ← add_sub_add_comm]
  grw [N.le_rank_triangular (u := u)]
  apply le_of_eq
  congr! <;> simp [funext_iff]

theorem convexOn_dilationSlope :
    ConvexOn ℝ .univ (N.dilationSlope t v <| frames g ·) := by
  have rank : ConvexOn ℝ .univ fun a => N.rank 0 (t • frames g a) v := by
    simpa [← frames_smul] using!
      (N.convexOn 0 g v).comp_linearMap ((t : ℝ) • .id)
  simpa [dilationSlope, div_eq_inv_mul] using!
    (rank.add_const (-Fintype.card ρ : ℝ)).smul (inv_nonneg.2 t.2)

theorem convexOn_rank_smul : ConvexOn ℝ .univ fun s : ℝ => N.rank 0 (frames g (s • a)) v :=
  (N.convexOn 0 g v).comp_linearMap (.toSpanSingleton ℝ _ a)

theorem continuous_rank_smul_add (b) (e : κ → ℝ) :
    Continuous fun t : ℝ≥0 => N.rank b (fun i => ((t • p i).1, (t • p i).2 + e i)) v := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  have convex :=
    ((N.convexOn b g v).translate_left (0, e ·)).comp_linearMap (.toSpanSingleton ℝ _ a)
  convert convex.locallyLipschitz.continuous.comp NNReal.continuous_coe using 2 with t
  simp only [frames, ← frame_smul]
  simp [frames.eq_unfold, frame, NNReal.smul_def]

variable {t v}

theorem rank_zero_zero (hv : v.mulVec.Surjective) : N.rank 0 0 v = Fintype.card ρ := by
  classical
  obtain ⟨w, hw⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  apply le_antisymm
  · simpa [Function.comp_def] using! N.rank_const_le 1 0 0 v
  · calc _ = N.rank 0 0 (v * w) := by simpa [hw] using (N.rank_one (ι := ρ) 1 0 0).symm
      _ ≤ _ := N.rank_mul_right_le 0 0 0 v w .const

theorem dilationSlope_eq_slope (hv : v.mulVec.Surjective) : N.dilationSlope t v (frames g a) =
    slope (fun s : ℝ => N.rank 0 (frames g (s • a)) v) 0 t := by
  simp [dilationSlope, slope_def_field, ← frames_smul, NNReal.smul_def, N.rank_zero_zero hv]

theorem dilationSlope_mem_Icc (hv : v.mulVec.Surjective) (ht : t ∈ Set.Ioc 0 1) :
    N.dilationSlope t v (frames g a) ∈
      Set.Icc (Fintype.card ρ - ∑ i, laplace (-a i)) (∑ i, laplace (a i) - Fintype.card ρ) := by
  obtain ⟨pos, le_one⟩ := ht
  let f (s : ℝ) := N.rank 0 (frames g (s • a)) v
  have zero := N.rank_zero_zero hv
  have mono := (N.convexOn_rank_smul v g a).slope_mono (Set.mem_univ 0)
  rw [N.dilationSlope_eq_slope g a hv]
  constructor
  · calc _ ≤ Fintype.card ρ - f (-1) := by
          gcongr
          simpa [f] using N.rank_zero_le v g (-a)
      _ = slope f 0 (-1) := by simp [slope_def_field, f, zero, div_neg]
      _ ≤ slope f 0 t := mono (by simp) (by simpa using pos.ne') (by linarith [t.coe_nonneg])
  · calc slope f 0 t ≤ slope f 0 1 := mono (by simpa using pos.ne') (by simp) le_one
      _ ≤ _ := by simpa [slope_def_field, f, zero] using N.rank_zero_le v g a

theorem tendsto_dilationSlope_smul_sub (hv : v.mulVec.Surjective) {c : ℝ≥0} (pos : 0 < c) :
    Tendsto (fun t => N.dilationSlope t v (c • p) - c * N.dilationSlope t v p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨y, limit⟩ : ∃ y, Tendsto (N.dilationSlope · v p) (𝓝[>] 0) (𝓝 y) := by
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have deriv := (N.convexOn_rank_smul v g a).hasDerivWithinAt_rightDeriv_of_mem_interior
      (x := 0) (by simp)
    exact ⟨_, by simpa only [N.dilationSlope_eq_slope g a hv] using!
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 deriv).comp (NNReal.map_coe_nhdsGT 0).le⟩
  have small : Tendsto (· * c) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using TendstoNhdsWithinIoi.mul_const (c := 0) pos tendsto_id
  have scaled (t) : N.dilationSlope t v (c • p) = c * N.dilationSlope (t * c) v p := by
    simp only [dilationSlope, mul_smul, NNReal.coe_mul]
    field
  simpa [scaled, mul_sub] using ((limit.comp small).sub limit).const_mul (c : ℝ)

end Rate

section Mean

variable {ι : Type*} {l : Filter ι} {μ : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hμ : l.IsGeneralizedLimit μ) {t : ι → ℝ≥0}
  (ht : Tendsto t l (𝓝[>] 0)) (N : ι → GaussianRank O)

variable (μ t) in
def meanDilationSlope : LabelledMatrixFun O (PartitionProfile × ℝ) :=
  fun _ _ _ _ v p => μ fun i => (N i).dilationSlope (t i) v p

include ht

theorem boundedAtFilter_dilationSlope ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ O⦄
    (hv : v.mulVec.Surjective) (p) : l.BoundedAtFilter fun i => (N i).dilationSlope (t i) v p := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  exact ((ht.eventually (Ioc_mem_nhdsGT one_pos)).mono fun i =>
    (N i).dilationSlope_mem_Icc g a hv).boundedAtFilter

include hμ

theorem isConvexDegree_meanDilationSlope {T : _ → ι → ι}
    (invariant : ∀ a f, l.BoundedAtFilter f → μ (f ∘ T a) = μ f)
    (rotates : ∀ a i, t (T a i) = t i ∧ N (T a i) = (N i).rotate a) :
    IsConvexDegree (meanDilationSlope μ t N) := by
  have bounded := boundedAtFilter_dilationSlope ht N
  let r (i) := (N i).dilationSlope (t i)
  refine {
    mul_mul_le L v θ p p' le card hv hv' := ?operations
    add_le {_ _ _ _ _ _ _ _ v} u v' p p' hv hv' := ?triangular
    fromBlocks_eq p p' _ _ := by
      simp [meanDilationSlope, dilationSlope_fromBlocks, ← map_add, Pi.add_def]
    one {κ _ _} p := (hμ.apply_eq_of_tendsto_sub_zero ?one).trans (hμ.map_const _)
    invariant g _ _ _ _ v hv := ?invariant
    convexOn {_ _ _ _ v} hv g := ⟨convex_univ, fun a _ b _ θ θ' hθ hθ' sum => ?convex⟩ }
  case operations =>
    have rank_le (i) : (N i).rank 0 (t i • p') (L * v * θ) ≤ (N i).rank 0 (t i • p) v :=
      (N i).rank_mul_mul_le v .const fun k k' ne =>
        (le k k' ne).imp (congrArg (_ • ·)) (mul_le_mul_of_nonneg_left · (t i).2)
    have rate_le (i) : r i (L * v * θ) p' ≤ r i v p :=
      div_le_div_of_nonneg_right (by grw [rank_le, card]) (t i).2
    exact hμ.mono ((bounded hv _).sub (bounded hv' _)) (.of_forall rate_le)
  case triangular =>
    refine (map_add ..).ge.trans
      (hμ.mono ?_ (.of_forall fun i => (N i).le_dilationSlope_fromBlocks _ v p v' p' u))
    exact (bounded (mulVec_surjective_fromBlocks_zero₂₁ hv hv') _).sub
      ((bounded hv _).add (bounded hv' _))
  case one =>
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have small : Tendsto (t · : ι → ℝ) l (𝓝[>] 0) := .comp (NNReal.map_coe_nhdsGT 0).le ht
    have deriv (j) : HasDerivAt (fun t : ℝ => laplace (t • a j)) (a j).2 0 := by
      simpa [laplace, mul_div_assoc] using ((hasDerivAt_mul_const (a j).2).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (siteVariance (a j).1 / 2))).exp
    have slope := (HasDerivAt.fun_sum (u := univ) fun j _ => deriv j).tendsto_slope_zero_right
    have limit : Tendsto (r · (1 : Matrix κ κ O) (frames g a)) l (𝓝 (∑ j, (a j).2)) :=
      (slope.comp small).congr fun i => by
        simp [r, dilationSlope, ← frames_smul, rank_zero_one, NNReal.smul_def,
          inv_mul_eq_div, Prod.zero_eq_mk]
    exact tendsto_sub_nhds_zero_iff.2 limit
  case invariant =>
    have renamed (g : LocalPerm) (p) : μ (r · v (Prod.map (g • ·) id ∘ p)) = μ (r · v p) := by
      simp [r, dilationSlope_localPerm_smul]
    refine g.induction_on renamed (fun a unit p => ?_) fun _ g' left right p =>
      (left (Prod.map (g' • ·) id ∘ p)).trans (right p)
    have slopes : (r · v (Prod.map (.rotate a) id ∘ p)) = (r · v p) ∘ T ⟨a, unit⟩ := by
      simp [r, funext_iff, rotates, dilationSlope_rotate]
    exact (congrArg μ slopes).trans (invariant _ _ (bounded hv p))
  case convex =>
    let s (a i) := r i v (frames g a)
    have slope_le (i) : s (θ • a + θ' • b) i ≤ θ * s a i + θ' * s b i :=
      ((N i).convexOn_dilationSlope (t i) v g).2 trivial trivial hθ hθ' sum
    have mean : l.BoundedAtFilter (θ • s a + θ' • s b) :=
      ((bounded hv _).smul _).add ((bounded hv _).smul _)
    calc μ (s (θ • a + θ' • b)) ≤ μ (θ • s a + θ' • s b) :=
          hμ.mono (mean.sub (bounded hv _)) (.of_forall slope_le)
      _ = θ • μ (s a) + θ' • μ (s b) := by simp only [map_add, map_smul]

end Mean

end GaussianRank

end Gaussian
