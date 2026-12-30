import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.DegreeFamilies
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Selection.ConvexDegreeLimits

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule NumberField IsDedekindDomain
  Filter Topology
open scoped NNReal

noncomputable section

namespace ExactProducts

variable {K : Type} [Field K] [NumberField K] {κ ρ : Type} [Fintype κ] [Fintype ρ]

theorem exists_isConvexDegree_tendsto {O : Type} [CommRing O] {I : Type*} (𝒰 : Ultrafilter I)
    {F : I → LabelledMatrixFun O ProfileWithHeight} {C : ℝ} (hF : ∀ᶠ i in 𝒰, IsConvexDegree (F i) ∧ Tail C (F i)) :
    ∃ f : LabelledMatrixFun O ProfileWithHeight, IsConvexDegree f ∧ Tail C f ∧
      ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p,
        Tendsto (fun i => F i v p) 𝒰 (𝓝 (f v p)) :=
  have h := tendstoDegree_ultralimitDegree 𝒰 C (hF.mono fun _ => And.left) (hF.mono fun _ => And.right)
  ⟨_, h.isConvexDegree (hF.mono fun _ => And.left),
    fun g a => le_of_tendsto (h.tendsto_pairDegree _ _) (hF.mono fun _ hi => hi.2 g a),
    fun hv p => h hv p⟩

theorem surjective_mapAlgebraMap {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S]
    {v : Matrix ρ κ R} (hv : v.mulVec.Surjective) : (v.mapAlgebraMap S).mulVec.Surjective := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  refine mulVec_surjective_iff_exists_right_inverse.2 ⟨u.map (algebraMap R S), ?_⟩
  rw [← Matrix.map_mul, hu, Matrix.map_one _ (map_zero _) (map_one _)]

namespace Family

theorem continuous_coord : Continuous (coord : Family K → Coord K → ℝ) := continuous_induced_dom

theorem continuous_coord_apply (τ : Coord K) : Continuous fun X : Family K => X.coord τ :=
  (continuous_apply τ).comp continuous_coord

theorem continuous_J {v : Matrix ρ κ K} (hv : v.mulVec.Surjective) (p) :
    Continuous fun X : Family K => X.J v p := continuous_coord_apply (.glob v hv p)

theorem continuous_Δ (𝔭) {v : Matrix ρ κ (𝓞 (AlgebraicClosure K))} (hv : v.mulVec.Surjective) (p) :
    Continuous fun X : Family K => X.Δ 𝔭 v p := continuous_coord_apply (.loc 𝔭 v hv p)

theorem tendsto_of_tendstoDegree {I : Type*} {l : Filter I} {X : I → Family K} {Y : Family K}
    (hJ : TendstoDegree (fun i => (X i).J) l Y.J)
    (hΔ : ∀ 𝔭, TendstoDegree (fun i => (X i).Δ 𝔭) l (Y.Δ 𝔭)) : Tendsto X l (𝓝 Y) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rintro (_ | ⟨v, hv, p⟩ | ⟨𝔭, v, hv, p⟩)
  · exact (((hJ.tendsto_pairDegree _ _).sub (hJ.tendsto_pairDegree _ _)).add_const 7).neg
  · exact hJ hv p
  · exact hΔ 𝔭 hv p

theorem exists_tendsto {I : Type*} (𝒰 : Ultrafilter I) (X : I → Family K) :
    ∃ Y : Family K, Tendsto X 𝒰 (𝓝 Y) := by
  have hJ := tendstoDegree_ultralimitDegree (F := fun i => (X i).J) 𝒰 1
    (.of_forall fun i => (X i).thin.toIsConvexDegree) (.of_forall fun i => (X i).tail)
  have hΔ (𝔭) := tendstoDegree_ultralimitDegree (F := fun i => (X i).Δ 𝔭) 𝒰 1
    (.of_forall fun i => (X i).convex 𝔭) (.of_forall fun i => (X i).tailAt 𝔭)
  refine ⟨⟨_, _, ⟨hJ.isConvexDegree (.of_forall fun i => (X i).thin.toIsConvexDegree),
    fun hv c hc p => ?_, fun g a => ?_⟩,
    fun 𝔭 => (hΔ 𝔭).isConvexDegree (.of_forall fun i => (X i).convex 𝔭),
    fun 𝔭 a => (hΔ 𝔭).hasOrderGE (.of_forall fun i => (X i).hasOrderGE 𝔭 a),
    fun 𝔭 _ _ _ _ _ hv p => ?_⟩, tendsto_of_tendstoDegree hJ hΔ⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hJ hv _) ((hJ hv p).const_mul _)
      (.of_forall fun i => (X i).thin.homogeneous hv c hc p)
  · exact le_of_tendsto' (hJ.tendsto_pairDegree _ _) fun i => (X i).thin.pairDegree_zero_le g a
  · exact le_of_tendsto_of_tendsto' (hΔ 𝔭 (surjective_mapAlgebraMap _ hv) p)
      (hJ (surjective_mapAlgebraMap _ hv) p) fun i => (X i).le 𝔭 hv p

theorem compactSpace : CompactSpace (Family K) :=
  ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ =>
    (exists_tendsto 𝒰 id).imp fun _ h => ⟨trivial, tendsto_id'.1 h⟩⟩

theorem continuous_defect (P) {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective) (p) :
    Continuous fun X : Family K => X.defect P v p :=
  continuous_finsetSum P fun 𝔭 _ => continuous_const.mul
    ((continuous_J (surjective_mapAlgebraMap _ hv) p).sub
      (continuous_Δ 𝔭 (surjective_mapAlgebraMap _ hv) p))

theorem isClosed_good : IsClosed {X : Family K | X.Good} :=
  isClosed_of_closure_subset fun _ hX P _ _ _ _ _ u p =>
    closure_minimal (s := {X : Family K | X.Good})
      (t := {X : Family K | X.defect P u.bordered p ≤ size u.bordered})
      (fun Y (hY : Y.Good) => hY P u p)
      (isClosed_le (continuous_defect P u.bordered_mulVec_surjective p) continuous_const) hX

def mix (X Y : Family K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : Family K where
  J := mixDegree a b X.J Y.J
  Δ 𝔭 := mixDegree a b (X.Δ 𝔭) (Y.Δ 𝔭)
  thin :=
    { toIsConvexDegree :=
        isConvexDegree_mixDegree X.thin.toIsConvexDegree Y.thin.toIsConvexDegree ha hb hab
      homogeneous hv c hc p := by
        simp only [mixDegree, X.thin.homogeneous hv c hc, Y.thin.homogeneous hv c hc]
        ring
      pairDegree_zero_le g c := (add_le_add
        (mul_le_mul_of_nonneg_left (X.thin.pairDegree_zero_le g c) ha)
        (mul_le_mul_of_nonneg_left (Y.thin.pairDegree_zero_le g c) hb)).trans_eq
        (by rw [← add_mul, hab, one_mul]) }
  convex 𝔭 := isConvexDegree_mixDegree (X.convex 𝔭) (Y.convex 𝔭) ha hb hab
  hasOrderGE 𝔭 x := hasOrderGE_mixDegree (X.hasOrderGE 𝔭 x) (Y.hasOrderGE 𝔭 x) a b
  le 𝔭 _ _ _ _ _ hv p := add_le_add (mul_le_mul_of_nonneg_left (X.le 𝔭 hv p) ha)
    (mul_le_mul_of_nonneg_left (Y.le 𝔭 hv p) hb)

variable (X Y : Family K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)

theorem coord_mix (τ) : (X.mix Y ha hb hab).coord τ = a * X.coord τ + b * Y.coord τ := by
  cases τ
  · simp only [coord, nu, pairDegree, mix, mixDegree]
    linear_combination 7 * hab
  all_goals rfl

theorem defect_mix (P) (v : Matrix ρ κ (𝓞 K)) (p) :
    (X.mix Y ha hb hab).defect P v p = a * X.defect P v p + b * Y.defect P v p := by
  simp only [defectOf, mix, mixDegree, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {X Y} in
theorem Good.mix (hX : X.Good) (hY : Y.Good) : (X.mix Y ha hb hab).Good := fun P _ _ _ _ _ u p =>
  (X.defect_mix Y ha hb hab P _ p).trans_le <| (add_le_add
    (mul_le_mul_of_nonneg_left (hX P u p) ha) (mul_le_mul_of_nonneg_left (hY P u p) hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])

end Family

end ExactProducts
