import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.HomotopyArgument
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_sub
open ArtinGalois.Z ArtinGalois.FineTriangulation ArtinGaloisProofs.SubdivisionArgument Filter

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem exists_lebesgueNumber_convexHull (U : X.Z → Set X.H) (hU : ∀ z : X.Z, z.1 ∈ X.cone → U z ∈ nhds z.1) {d : ℕ} (t : Fin d → X.H)
    (ht : ∀ i, t i ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d' : ℕ} (s : Fin d' → X.H), (∀ i, s i ∈ convexHull ℝ (Set.range t)) →
      (∀ i i', ‖s i - s i'‖ ≤ δ) → ArtinGalois.SmallRelativeCycleSubdivision.Tiny X U (lift X q s) := by
  have hCc : IsCompact (convexHull ℝ (Set.range t)) := (Set.finite_range t).isCompact_convexHull (𝕜 := ℝ)
  have hCone : convexHull ℝ (Set.range t) ⊆ X.cone := convexHull_subset_of_verticesIn (ArtinGaloisProofs.CapProductCycle.cone_convex X) ht
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric
    (c := fun y : convexHull ℝ (Set.range t) => interior (U (y.1, q))) hCc (fun _ => isOpen_interior) (by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hU (y, q) (hCone hy))⟩)
  refine ⟨δ / 2, by positivity, fun {d'} s hs hm => ?_⟩
  rcases Nat.eq_zero_or_pos d' with h0 | hpos
  · exact Or.inl h0
  · right
    obtain ⟨y, hy⟩ := hδ' (s ⟨0, hpos⟩) (hs _)
    refine ⟨(y.1, q), hCone y.2, fun i => ⟨rfl, interior_subset (hy ?_)⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖s i - s ⟨0, hpos⟩‖ < δ
    linarith [hm i ⟨0, hpos⟩]

theorem ev_fine (U : X.Z → Set X.H) (hU : ∀ z : X.Z, z.1 ∈ X.cone → U z ∈ nhds z.1) (k : ℕ)
    (t : Fin (k + 1) → X.H) (ht : ∀ i, t i ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∀ᶠ j in atTop, ForallSupport (fun s : Fin (k + 1) → X.H =>
      ArtinGalois.SmallRelativeCycleSubdivision.Tiny X U (lift X q s) ∧ ∀ i, s i ∈ convexHull ℝ (Set.range t))
      ((sdM k ^ j) (Finsupp.single t 1)) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_lebesgueNumber_convexHull X U hU t ht q
  have hr0 : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
  have hr1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hD : ForallSupport (MeshLe (∑ i, ∑ i', ‖t i - t i'‖)) (Finsupp.single t (1 : ℤ)) :=
    forallSupport_single fun i i' =>
      (Finset.single_le_sum (f := fun i' => ‖t i - t i'‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i')).trans
      (Finset.single_le_sum (f := fun i => ∑ i', ‖t i - t i'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hH : ForallSupport (VerticesIn (convexHull ℝ (Set.range t))) (Finsupp.single t (1 : ℤ)) :=
    forallSupport_single fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hT : Tendsto (fun j : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ j * ∑ i, ∑ i', ‖t i - t i'‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (∑ i, ∑ i', ‖t i - t i'‖)
  filter_upwards [hT.eventually (Iic_mem_nhds hδ)] with j hj
  intro s hs
  have hm := meshLe_subdivisionMap_pow k j _ hD s hs
  have hin := verticesIn_subdivisionMap_pow (convex_convexHull ℝ _) k j hH s hs
  exact ⟨hδ' s hin fun i i' => (hm i i').trans hj, hin⟩

def gF (k j : ℕ) (F : (Fin (k + 1) → X.Z) → ℂ) (u : Fin (k + 1) → X.Z) : ℂ :=
  prL X F (ComponentLiftOnChains X (u 0).2 (k + 1) ((sdM k ^ j) (Finsupp.single (pts X u) 1)))

theorem faceFunction_translate_invariant (k j : ℕ) (F : (Fin (k + 1) → X.Z) → ℂ) (hF : ∀ g σ, F (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = F σ)
    (g : GL (Fin N) K) (u : Fin (k + 1) → X.Z) : gF X k j F (ArtinGalois.SmallTriangulationOrientation.tr X g u) = gF X k j F u := by
  have e1 : Finsupp.single (pts X (ArtinGalois.SmallTriangulationOrientation.tr X g u)) (1 : ℤ) = PointChainAction X g (k + 1) (Finsupp.single (pts X u) 1) := by
    rw [pointChainAction_single]; rfl
  unfold gF
  rw [e1, subdivision_pow_comm_Pm]
  show prL X F (ComponentLiftOnChains X (iK K N g • (u 0).2) (k + 1) _) = _
  rw [Ml_Pm_eq_mapDomain, pairing_mapDomain_translate X F hF]

theorem g_bd (k j : ℕ) (F : (Fin (k + 1) → X.Z) → ℂ) (σ : Fin (k + 2) → X.Z) (hσ : ∀ i i', (σ i).2 = (σ i').2) :
    prL X F (ComponentLiftOnChains X (σ 0).2 (k + 1) ((sdM k ^ j) (bdM k (Finsupp.single (pts X σ) 1)))) =
      ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * gF X k j F (fun x => σ (i.succAbove x)) := by
  rw [boundaryMap_single, one_smul, bdS, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul]
  simp only [gF]
  rw [hσ (i.succAbove 0) 0]
  push_cast
  rfl

end ArtinGaloisProofs.v6_sub
