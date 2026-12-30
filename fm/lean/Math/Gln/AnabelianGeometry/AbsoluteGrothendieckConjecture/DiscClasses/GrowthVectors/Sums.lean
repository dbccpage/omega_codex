import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.Basic

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

variable {μ : ℝ}

def growthVectorSums₂ (r : Fin (m + 1) → ℝ) (μ : ℝ) (S : Set CC) : AddSubgroup (Fin R → LeafSeriesFractionField m CC) :=
  AddSubgroup.closure {ψ | ∃ y ∈ S, ψ ∈ L.GrowthSpace r μ y}

variable {L}

theorem mem_growthVectorSums_of_growthVector {S : Set CC} {y : CC} (hy : y ∈ S) {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ L.GrowthSpace r μ y) :
    ψ ∈ growthVectorSums₂ L r μ S := AddSubgroup.subset_closure ⟨y, hy, hψ⟩

theorem growthVectorSums_mono {S S' : Set CC} (hS : S ⊆ S') : growthVectorSums₂ L r μ S ≤ growthVectorSums₂ L r μ S' :=
  AddSubgroup.closure_mono fun _ ⟨y, hy, hψ⟩ => ⟨y, hS hy, hψ⟩

theorem isCocycleWithLocalizedMinors_of_mem_growthVectorSums (H : growthVectorHypotheses L r μ) {S : Set CC} {u : Fin R → LeafSeriesFractionField m CC} (hu : u ∈ growthVectorSums₂ L r μ S) : IsCocycleWithLocalizedMinors L r u := by
  induction hu using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨y, -, hy⟩ := hx; exact isCocycleWithLocalizedMinors_of_growthVector hy
  | zero => exact ⟨L.W1.zero_mem, 0, th_Bd_zero L 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, K, hK⟩ := hx
    obtain ⟨h2, K', hK'⟩ := hy
    exact ⟨L.W1.add_mem h1 h2, _, classNormLe_add L H.hr hK hK'⟩
  | neg x _ hx =>
    obtain ⟨h1, K, hK⟩ := hx
    exact ⟨L.W1.neg_mem h1, K, classNormLe_neg L hK⟩

theorem growthVectorSums_connectionPolynomial_bound (H : growthVectorHypotheses L r μ) {S : Set CC} {u : Fin R → LeafSeriesFractionField m CC} (hu : u ∈ growthVectorSums₂ L r μ S) :
    ∃ (Γ : Finset CC) (K : ℝ), (∀ y ∈ Γ, y ∈ S) ∧ 0 ≤ K ∧
      ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ μ P B → L.Bd r (L.pol P u) (B * K) := by
  classical
  induction hu using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨K, hK, hx⟩ := (th_Gr_iff H).mp hx
    exact ⟨{y}, K, by simpa using hy, hK, fun P B _ hP => bounded_of_growthVectorBound (H.m4 y x K hK hx P B hP)⟩
  | zero => exact ⟨∅, 0, by simp, le_rfl, fun P B _ _ => by rw [pol_zero_right]; exact th_Bd_zero L _⟩
  | add x y _ _ hx hy =>
    obtain ⟨Γ, K, h1, h2, h3⟩ := hx
    obtain ⟨Γ', K', h1', h2', h3'⟩ := hy
    refine ⟨Γ ∪ Γ', max K K', fun y hy => (Finset.mem_union.mp hy).elim (h1 y) (h1' y), le_max_of_le_left h2,
      fun P B hB hP => ?_⟩
    rw [pol_add_right, mul_max_of_nonneg _ _ hB]
    exact classNormLe_add L H.hr (h3 P B hB fun γ hγ => hP γ (Finset.mem_union_left _ hγ))
      (h3' P B hB fun γ hγ => hP γ (Finset.mem_union_right _ hγ))
  | neg x _ hx =>
    obtain ⟨Γ, K, h1, h2, h3⟩ := hx
    exact ⟨Γ, K, h1, h2, fun P B hB hP => by rw [pol_neg_right]; exact classNormLe_neg L (h3 P B hB hP)⟩

theorem mem_W0_of_separated_growthVectorSums (H : growthVectorHypotheses L r μ) {S S' : Set CC} (hS : ∀ y ∈ S, ∀ y' ∈ S', μ < ‖y - y'‖)
    {u u' : Fin R → LeafSeriesFractionField m CC} (hu : u ∈ growthVectorSums₂ L r μ S) (hu' : u' ∈ growthVectorSums₂ L r μ S') (h0 : u + u' ∈ L.W0) :
    u ∈ L.W0 := by
  obtain ⟨Γ, K, h1, h2, h3⟩ := growthVectorSums_connectionPolynomial_bound H hu
  obtain ⟨Γ', K', h1', h2', h3'⟩ := growthVectorSums_connectionPolynomial_bound H hu'
  refine H.sep u fun ε hε => ?_
  have hM : 0 < max K K' + 1 := by have := le_max_left K K'; linarith
  have hδ : 0 < ε / (max K K' + 1) := div_pos hε hM
  obtain ⟨P, hP, hP'⟩ := H.ru4 Γ Γ' _ (fun γ hγ γ' hγ' => hS γ (h1 γ hγ) γ' (h1' γ' hγ')) hδ
  have hb := Bd_add_W0 L H.hr (classNormLe_neg L (classNormLe_add L H.hr (h3 _ _ hδ.le hP) (h3' _ _ hδ.le hP')))
    (H.n0 P _ h0)
  have e : -(L.pol (P - 1) u + L.pol P u') + L.pol P (u + u') = u := by
    rw [connectionPolynomial_sub, connectionPolynomial_one, pol_add_right]; abel
  rw [e, ← mul_max_of_nonneg _ _ hδ.le] at hb
  refine classNormLe_mono L H.hr0.le hb ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  nlinarith

theorem smul_mem_growthVectorSums₂ (H : growthVectorHypotheses L r μ) {S : Set CC} (hS : ∀ y ∈ S, ∀ a, y + L.β 0 a ∈ S) {c : LeafSeriesFractionField m CC}
    (hc : MemLocalizationAwayS L.β r c) {u : Fin R → LeafSeriesFractionField m CC} (hu : u ∈ growthVectorSums₂ L r μ S) : c • u ∈ growthVectorSums₂ L r μ S := by
  induction hu using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨K, hK, hx⟩ := (th_Gr_iff H).mp hx
    obtain ⟨K', hc⟩ := hc
    obtain ⟨B, T, g, e, hg⟩ := th_pieces H.hr0 hc
    rw [e, Finset.sum_smul]
    refine AddSubgroup.sum_mem _ fun a ha => mem_growthVectorSums_of_growthVector (hS y hy (a 0)) ?_
    have := H.m1 y x K hK hx a (g a) _ B (hg a ha)
    exact ⟨this.1, _, this.2⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

theorem th_cl_shift (H : growthVectorHypotheses L r μ) (x : CC) :
    ∀ y ∈ {y | Near (L.β 0) μ x y}, ∀ a, y + L.β 0 a ∈ {y | Near (L.β 0) μ x y} :=
  fun y hy a => th_Near_trans H hy (th_Near_shift H y a)

theorem not_near_add_form (H : growthVectorHypotheses L r μ) (x : CC) :
    ∀ y ∈ {y | ¬ Near (L.β 0) μ x y}, ∀ a, y + L.β 0 a ∈ {y | ¬ Near (L.β 0) μ x y} :=
  fun y hy a hn => hy (th_Near_trans H hn (th_Near_symm H (th_Near_shift H y a)))

theorem th_cl_sep (H : growthVectorHypotheses L r μ) (x : CC) {u u' : Fin R → LeafSeriesFractionField m CC}
    (hu : u ∈ growthVectorSums₂ L r μ {y | Near (L.β 0) μ x y}) (hu' : u' ∈ growthVectorSums₂ L r μ {y | ¬ Near (L.β 0) μ x y})
    (h0 : u + u' ∈ L.W0) : u ∈ L.W0 := mem_W0_of_separated_growthVectorSums H (fun _ hy _ hy' => th_far H hy hy') hu hu' h0

theorem mem_classPart_of_near_growthVector (H : growthVectorHypotheses L r μ) {x y : CC} (hxy : Near (L.β 0) μ x y) {v : Fin R → LeafSeriesFractionField m CC}
    (hv : v ∈ L.GrowthSpace r μ y) : v ∈ L.GrowthClassSpan r μ x := by
  obtain ⟨a, ha⟩ := hxy
  obtain ⟨K, hK, hv⟩ := (th_Gr_iff H).mp hv
  have h1 := H.m1 y v K hK hv (fun _ => -a) 1 1 0 (gaussLe_one₂ r)
  have h2 := H.m2 _ _ _ (by simpa using hK) h1 x (by
    rwa [th_β_neg H, norm_sub_rev, show y + -L.β 0 a - x = y - x - L.β 0 a by ring])
  have h3 : _ ∈ L.GrowthClassSpan r μ x := Submodule.subset_span ⟨h2.1, _, h2.2⟩
  have hne : ((sK m CC)⁻¹ ^ 0 * ik (br L.β (fun _ => -a) * 1) : LeafSeriesFractionField m CC) ≠ 0 := by
    rw [pow_zero, one_mul, mul_one]; exact toFraction_ne_zero (expSeries_ne_zero₂ _)
  exact (Submodule.smul_mem_iff _ hne).mp h3

theorem W0_le_classPart (H : growthVectorHypotheses L r μ) (x : CC) : L.W0 ≤ L.GrowthClassSpan r μ x := fun _ hv =>
  Submodule.subset_span ⟨H.le01 hv, 0, (growthVectorBound_of_mem_W0 H x hv 0).2⟩

theorem growthVectors_mem_classPart (H : growthVectorHypotheses L r μ) (x : CC) : ∀ ψ ∈ L.GrowthClassSpan r μ x, L.LeafThetaConnection ψ ∈ L.GrowthClassSpan r μ x := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨K, hK, hv⟩ := (th_Gr_iff H).mp hv
    obtain ⟨B, -, hB⟩ := H.ru2 {x} Polynomial.X
    have := H.m4 x v K hK hv _ B hB
    rw [connectionPolynomial_X] at this
    rw [← sK_smul_nabla_eq_theta]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨this.1, _, this.2⟩)
  | zero => rw [rowTheta_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [rowTheta_add]; exact add_mem hu hv
  | smul c v hv0 hv => rw [rowTheta_smul]; exact add_mem (Submodule.smul_mem _ _ hv0) (Submodule.smul_mem _ _ hv)

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
