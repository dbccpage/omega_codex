import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.Sums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.BoundedDecomposition

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

variable {μ : ℝ}

structure th_Nf (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ)
    (π : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin R → LeafSeriesFractionField m CC)) (e : Fin R → Fin R → LeafSeriesFractionField m CC) (C : ℝ) : Prop where
  hC : 0 ≤ C
  ker : ∀ ψ, π ψ = 0 ↔ ψ ∈ L.W0
  bd : ∀ ψ K, L.Bd r ψ K → ∀ j, NLe L.β r (π ψ j) (C * K)
  mr : ∀ j, IsCocycleWithLocalizedMinors L r (e j)
  gen : ∀ ψ ∈ L.W1, ψ - ∑ j, π ψ j • e j ∈ L.W0

variable {L} {π : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin R → LeafSeriesFractionField m CC)} {e : Fin R → Fin R → LeafSeriesFractionField m CC} {C : ℝ}

theorem leaf_localizedNormLe_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) {K : ℝ}
    (hF : ∀ i ∈ s, NLe L.β r (F i) K) : NLe L.β r (∑ i ∈ s, F i) K :=
  Finset.sum_induction F (fun x => NLe L.β r x K)
    (fun _ _ a b => by simpa only [max_self] using NLe_add hr a b) NLe_zero hF

theorem th_gens_of (N : th_Nf L r π e C) (Γ : Finset CC) (φ : Fin R → CC → Fin R → LeafSeriesFractionField m CC)
    (h1 : ∀ j, ∀ γ ∈ Γ, φ j γ ∈ L.GrowthSpace r μ γ) (h2 : ∀ j, e j - ∑ γ ∈ Γ, φ j γ ∈ L.W0) :
    ∃ (q : ℕ) (v : Fin q → Fin R → LeafSeriesFractionField m CC) (γ : Fin q → CC), Gens L r μ v γ := by
  let E := (Fintype.equivFin (Fin R × Γ)).symm
  refine ⟨_, fun k => φ (E k).1 (E k).2, fun k => (E k).2, fun k => h1 _ _ (E k).2.2, fun ψ hψ => ?_⟩
  obtain ⟨hψ, K, hK⟩ := hψ
  refine ⟨fun k => π ψ (E k).1, fun k => ⟨_, N.bd ψ K hK _⟩, ?_⟩
  rw [E.sum_comp fun x => π ψ x.1 • φ x.1 x.2, Fintype.sum_prod_type]
  have := L.W0.add_mem (N.gen ψ hψ) (L.W0.sum_mem fun j (_ : j ∈ Finset.univ) => L.W0.smul_mem (π ψ j) (h2 j))
  simp only [smul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] at this
  convert this using 3 with j
  rw [← Finset.sum_coe_sort Γ (φ j), Finset.smul_sum]

theorem th_barGenerator (H : growthVectorHypotheses L r μ) (N : th_Nf L r π e C) {q : ℕ} {v : Fin q → Fin R → LeafSeriesFractionField m CC} {γ : Fin q → CC}
    (G : Gens L r μ v γ) : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ ψ ∈ L.W1, ∀ K : ℝ, 0 ≤ K → L.Bd r ψ K →
      ∃ c : Fin q → LeafSeriesFractionField m CC, (∀ k, NLe L.β r (c k) (C1 * K)) ∧ ψ - ∑ k, c k • v k ∈ L.W0 := by
  choose c hc h0 using fun j => G.2 (e j) (N.mr j)
  choose K' hK' using hc
  obtain ⟨M, hM⟩ := (Set.finite_range fun x : Fin R × Fin q => K' x.1 x.2).bddAbove
  refine ⟨C * max M 0, mul_nonneg N.hC (le_max_right _ _), fun ψ hψ K hK hb =>
    ⟨fun k => ∑ j, π ψ j * c j k, fun k => leaf_localizedNormLe_sum H.hr _ _ fun j _ => ?_, ?_⟩⟩
  · refine NLe_mono H.hr0.le (NLe_mul H.hr H.hβ (N.bd ψ K hb j) (hK' j k)) ?_
    rw [mul_right_comm C _ K]
    exact mul_le_mul_of_nonneg_left ((hM ⟨(j, k), rfl⟩).trans (le_max_left _ _)) (mul_nonneg N.hC hK)
  · have := L.W0.add_mem (N.gen ψ hψ) (L.W0.sum_mem fun j (_ : j ∈ Finset.univ) => L.W0.smul_mem (π ψ j) (h0 j))
    simp only [smul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel, Finset.smul_sum, smul_smul] at this
    rw [Finset.sum_comm] at this
    simpa only [Finset.sum_smul] using this

theorem exists_boundedDecomposition_of_bounded (H : growthVectorHypotheses L r μ) (N : th_Nf L r π e C) {q : ℕ} {v : Fin q → Fin R → LeafSeriesFractionField m CC} {γ : Fin q → CC}
    (G : Gens L r μ v γ) {Γ : Finset CC} (hΓ : ∀ k a, ∃ y' ∈ Γ, ‖y' - (γ k + L.β 0 a)‖ ≤ μ) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ ψ ∈ L.W1, ∀ K : ℝ, 0 ≤ K → L.Bd r ψ K → th_Dec L r μ Γ ψ (C2 * K) := by
  obtain ⟨C1, hC1, h1⟩ := th_barGenerator H N G
  choose K' hK0 hK' using fun k => (th_Gr_iff H).mp (G.1 k)
  obtain ⟨M, hM⟩ := (Set.finite_range K').bddAbove
  refine ⟨C1 * max M 0, mul_nonneg hC1 (le_max_right _ _), fun ψ hψ K hK hb => ?_⟩
  obtain ⟨c, hc, h0⟩ := h1 ψ hψ K hK hb
  rw [← sub_add_cancel ψ (∑ k, c k • v k), mul_right_comm]
  exact th_Dec_add H (boundedDecomposition_of_mem_W0 H Γ h0 _) (th_Dec_sum H _ _ fun k _ => th_Dec_smul H (hΓ k) (le_max_right _ _)
    (mul_nonneg hC1 hK) (growthVectorBound_mono H (hK' k) ((hM ⟨k, rfl⟩).trans (le_max_left _ _))) (hc k))

theorem th_W1_eq (H : growthVectorHypotheses L r μ) (N : th_Nf L r π e C) {q : ℕ} {v : Fin q → Fin R → LeafSeriesFractionField m CC} {γ : Fin q → CC}
    (G : Gens L r μ v γ) : L.W1 = L.W0 ⊔ Submodule.span (LeafSeriesFractionField m CC) (Set.range v) := by
  refine le_antisymm (fun ψ hψ => ?_) (sup_le H.le01 (Submodule.span_le.mpr ?_))
  · rw [← sub_add_cancel ψ (∑ j, π ψ j • e j)]
    refine add_mem (Submodule.mem_sup_left (N.gen ψ hψ)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    obtain ⟨c, -, h0⟩ := G.2 (e j) (N.mr j)
    rw [← sub_add_cancel (e j) (∑ k, c k • v k)]
    exact add_mem (Submodule.mem_sup_left h0) (Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
  · rintro _ ⟨k, rfl⟩
    exact (G.1 k).1

theorem classPart_eq_W0_sup_span (H : growthVectorHypotheses L r μ) {q : ℕ} {v : Fin q → Fin R → LeafSeriesFractionField m CC} {γ : Fin q → CC}
    (G : Gens L r μ v γ) (x : CC) :
    L.GrowthClassSpan r μ x = L.W0 ⊔ Submodule.span (LeafSeriesFractionField m CC) (v '' {k | Near (L.β 0) μ x (γ k)}) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun ψ hψ => ?_) (sup_le (W0_le_classPart H x) (Submodule.span_le.mpr ?_))
  · obtain ⟨c, hc, h0⟩ := G.2 ψ (isCocycleWithLocalizedMinors_of_growthVector hψ)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => Near (L.β 0) μ x (γ k)), sub_add_eq_sub_sub,
      sub_eq_add_neg] at h0
    have a0 : ψ ∈ growthVectorSums₂ L r μ {y | Near (L.β 0) μ x y} := mem_growthVectorSums_of_growthVector (y := x) (th_Near_refl H x) hψ
    have a1 : ∑ k ∈ Finset.univ.filter fun k => Near (L.β 0) μ x (γ k), c k • v k ∈
        growthVectorSums₂ L r μ {y | Near (L.β 0) μ x y} := AddSubgroup.sum_mem _ fun k hk =>
      smul_mem_growthVectorSums₂ H (th_cl_shift H x) (hc k) (mem_growthVectorSums_of_growthVector (y := γ k) (Finset.mem_filter.mp hk).2 (G.1 k))
    have a2 : ∑ k ∈ Finset.univ.filter fun k => ¬ Near (L.β 0) μ x (γ k), c k • v k ∈
        growthVectorSums₂ L r μ {y | ¬ Near (L.β 0) μ x y} := AddSubgroup.sum_mem _ fun k hk =>
      smul_mem_growthVectorSums₂ H (not_near_add_form H x) (hc k) (mem_growthVectorSums_of_growthVector (y := γ k) (Finset.mem_filter.mp hk).2 (G.1 k))
    have h1 := th_cl_sep H x (sub_mem a0 a1) (neg_mem a2) h0
    rw [← sub_add_cancel ψ (∑ k ∈ Finset.univ.filter fun k => Near (L.β 0) μ x (γ k), c k • v k)]
    exact add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right (Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)))
  · rintro _ ⟨k, hk, rfl⟩
    exact mem_classPart_of_near_growthVector H hk (G.1 k)

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
