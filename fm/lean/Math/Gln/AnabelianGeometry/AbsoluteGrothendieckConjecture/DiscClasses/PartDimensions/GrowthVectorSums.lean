import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.PartDimensions.Representatives

namespace AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ} {μ : ℝ}

def growthVectorSums (r : Fin (m + 1) → ℝ) (μ : ℝ) (S : Set CC) : AddSubmonoid (Fin R → LeafSeriesFractionField m CC) :=
  AddSubmonoid.closure {o | ∃ c ∈ S, o ∈ L.GrowthSpace r μ c}

theorem exists_growth_constant_of_mem (hr : 0 ≤ r 0) (hμ : 0 ≤ μ) {γ : CC} {v : Fin R → LeafSeriesFractionField m CC} (hv : v ∈ L.GrowthSpace r μ γ) :
    ∃ K, 0 ≤ K ∧ GrK L r μ γ v K := by
  obtain ⟨h1, K, h2⟩ := hv
  exact ⟨max K 0, le_max_right _ _, h1, fun k => classNormLe_mono L hr (h2 k)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hμ k))⟩

theorem growthSpace_add_mem (hr : ∀ i, 0 ≤ r i) (hμ : 0 ≤ μ) {γ : CC} {v v' : Fin R → LeafSeriesFractionField m CC} (hv : v ∈ L.GrowthSpace r μ γ)
    (hv' : v' ∈ L.GrowthSpace r μ γ) : v + v' ∈ L.GrowthSpace r μ γ := by
  obtain ⟨h1, K, h2⟩ := hv
  obtain ⟨h1', K', h2'⟩ := hv'
  refine ⟨L.W1.add_mem h1 h1', max K K', fun k => ?_⟩
  rw [pol_add_right, max_mul_of_nonneg _ _ (pow_nonneg hμ k)]
  exact classNormLe_add L hr (h2 k) (h2' k)

theorem mem_growthSpace_of_norm_sub_le (hM : Mul_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hr : 0 ≤ r 0) {γ γ' : CC}
    {v : Fin R → LeafSeriesFractionField m CC} (hv : v ∈ L.GrowthSpace r μ γ) (hγ : ‖γ' - γ‖ ≤ μ) : v ∈ L.GrowthSpace r μ γ' := by
  obtain ⟨K, hK, h1⟩ := exists_growth_constant_of_mem L hr hC.1.le hv
  have := (hM CC m h R f L r μ hS hC γ v K hK h1).2.1 γ' hγ
  exact ⟨this.1, K, this.2⟩

theorem smul_mem_growthVectorSums (hM : Mul_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hr : 0 ≤ r 0) {γ : CC}
    {v : Fin R → LeafSeriesFractionField m CC} (hv : v ∈ L.GrowthSpace r μ γ) {c : LeafSeriesFractionField m CC} (hc : MemLocalizationAwayS L.β r c) {S : Set CC}
    (hγ : ∀ a, γ + L.β 0 a ∈ S) : c • v ∈ growthVectorSums L r μ S := by
  obtain ⟨K, hK, h1⟩ := exists_growth_constant_of_mem L hr hC.1.le hv
  obtain ⟨K', B, g0, e, T, g, e', hg⟩ := hc
  have e1 : c = ∑ a ∈ T, (sK m CC)⁻¹ ^ B * ik (br L.β a * g a) := by
    rw [← Finset.mul_sum, ← map_sum, ← e', ← e, inv_pow, mul_comm c, inv_mul_cancel_left₀ (pow_ne_zero _ sK_ne)]
  rw [e1, Finset.sum_smul]
  refine AddSubmonoid.sum_mem _ fun a ha => AddSubmonoid.subset_closure ⟨_, hγ (a 0), ?_⟩
  have := (hM CC m h R f L r μ hS hC γ v K hK h1).1 a (g a) _ B (hg a ha)
  exact ⟨this.1, _, this.2⟩

theorem exists_far_finset_sum_of_mem_growthVectorSums (hM : Mul_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hr : ∀ i, 0 ≤ r i) {S : Set CC}
    {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ growthVectorSums L r μ S) :
    ∃ (T : Finset CC) (w : CC → Fin R → LeafSeriesFractionField m CC), Far T μ ∧ (∀ t ∈ T, t ∈ S ∧ w t ∈ L.GrowthSpace r μ t) ∧
      ψ = ∑ t ∈ T, w t := by
  classical
  induction hψ using AddSubmonoid.closure_induction_left with
  | zero => exact ⟨∅, 0, by simp [Far], by simp, by simp⟩
  | add_left o ho y _ ih =>
    obtain ⟨T, w, h1, h2, h3⟩ := ih
    obtain ⟨c, hc, ho⟩ := ho
    by_cases hn : ∃ t ∈ T, ‖t - c‖ ≤ μ
    · obtain ⟨t, ht, hn⟩ := hn
      refine ⟨T, fun u => (if u = t then o else 0) + w u, h1, fun u hu => ⟨(h2 u hu).1, ?_⟩, ?_⟩
      · by_cases e : u = t
        · subst e
          simp only [if_true]
          exact growthSpace_add_mem L hr hC.1.le (mem_growthSpace_of_norm_sub_le L hM hS hC (hr 0) ho hn) (h2 u hu).2
        · simpa [e] using (h2 u hu).2
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T t, if_pos ht, h3]
    · push Not at hn
      have hcT : c ∉ T := fun h' => by
        have := hn c h'
        rw [sub_self, norm_zero] at this
        exact absurd hC.1 this.not_gt
      refine ⟨insert c T, fun u => if u = c then o else w u, fun a ha b hb hab => ?_, fun u hu => ?_, ?_⟩
      · rcases Finset.mem_insert.mp ha with e | ha <;> rcases Finset.mem_insert.mp hb with e' | hb
        · exact absurd (e.trans e'.symm) hab
        · rw [e, norm_sub_rev]; exact hn b hb
        · rw [e']; exact hn a ha
        · exact h1 a ha b hb hab
      · by_cases e : u = c
        · subst e; simpa using ⟨hc, ho⟩
        · simpa [e] using h2 u ((Finset.mem_insert.mp hu).resolve_left e)
      · rw [Finset.sum_insert hcT, if_pos rfl, h3]
        congr 1
        exact Finset.sum_congr rfl fun u hu => (if_neg fun (e : u = c) => hcT (e ▸ hu)).symm

theorem exists_separated_fin_sum_of_mem_growthVectorSums (hM : Mul_Cut p) (hS : ExistsDiscData L r) (hC : Cond L μ r) (hr : ∀ i, 0 ≤ r i) {S : Set CC}
    {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ growthVectorSums L r μ S) :
    ∃ (q : ℕ) (y : Fin q → CC) (w : Fin q → Fin R → LeafSeriesFractionField m CC), (∀ i i', i ≠ i' → μ < ‖y i - y i'‖) ∧
      (∀ i, y i ∈ S ∧ w i ∈ L.GrowthSpace r μ (y i)) ∧ ψ = ∑ i, w i := by
  obtain ⟨T, w, h1, h2, h3⟩ := exists_far_finset_sum_of_mem_growthVectorSums L hM hS hC hr hψ
  refine ⟨T.card, fun i => T.equivFin.symm i, fun i => w (T.equivFin.symm i), fun i i' hi =>
    h1 _ (Subtype.mem _) _ (Subtype.mem _) fun e => hi (T.equivFin.symm.injective (Subtype.ext e)),
    fun i => h2 _ (Subtype.mem _), ?_⟩
  rw [h3, ← Finset.sum_coe_sort T w]
  exact (T.equivFin.symm.sum_comp fun t : T => w t).symm

theorem isCocycleWithLocalizedMinors_zero : IsCocycleWithLocalizedMinors L r 0 := ⟨L.W1.zero_mem, 0, Bd_of_mem_W0 L L.W0.zero_mem 0⟩

theorem isCocycleWithLocalizedMinors_add (hr : ∀ i, 0 ≤ r i) {ψ φ : Fin R → LeafSeriesFractionField m CC} (h1 : IsCocycleWithLocalizedMinors L r ψ) (h2 : IsCocycleWithLocalizedMinors L r φ) :
    IsCocycleWithLocalizedMinors L r (ψ + φ) := by
  obtain ⟨a, K, b⟩ := h1
  obtain ⟨a', K', b'⟩ := h2
  exact ⟨L.W1.add_mem a a', _, classNormLe_add L hr b b'⟩

theorem isCocycleWithLocalizedMinors_smul (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) {c : LeafSeriesFractionField m CC}
    (hc : MemLocalizationAwayS L.β r c) {ψ : Fin R → LeafSeriesFractionField m CC} (h1 : IsCocycleWithLocalizedMinors L r ψ) : IsCocycleWithLocalizedMinors L r (c • ψ) := by
  obtain ⟨a, K, b⟩ := h1
  obtain ⟨K', hc⟩ := hc
  exact ⟨L.W1.smul_mem c a, _, classNormLe_smul L hr expSeries_mul_expSeries hβ hc b⟩

theorem isCocycleWithLocalizedMinors_of_mem_growthSpace {γ : CC} {v : Fin R → LeafSeriesFractionField m CC} (hv : v ∈ L.GrowthSpace r μ γ) : IsCocycleWithLocalizedMinors L r v := by
  obtain ⟨h1, K, h2⟩ := hv
  exact ⟨h1, _, by simpa only [pow_zero, connectionPolynomial_one] using h2 0⟩

theorem isCocycleWithLocalizedMinors_sum_and_map_sum (hr : ∀ i, 0 ≤ r i) {V ι : Type} [AddCommGroup V] (j : (Fin R → LeafSeriesFractionField m CC) → V)
    (hj : ∀ ψ, IsCocycleWithLocalizedMinors L r ψ → ∀ ψ', IsCocycleWithLocalizedMinors L r ψ' → j (ψ + ψ') = j ψ + j ψ') (s : Finset ι) (F : ι → Fin R → LeafSeriesFractionField m CC)
    (hF : ∀ i ∈ s, IsCocycleWithLocalizedMinors L r (F i)) : IsCocycleWithLocalizedMinors L r (∑ i ∈ s, F i) ∧ j (∑ i ∈ s, F i) = ∑ i ∈ s, j (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hj 0 (isCocycleWithLocalizedMinors_zero L) 0 (isCocycleWithLocalizedMinors_zero L)
    exact ⟨by simpa using isCocycleWithLocalizedMinors_zero L, by simpa using this⟩
  | insert a s ha ih =>
    have h1 := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have h2 := hF a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨isCocycleWithLocalizedMinors_add L hr h2 h1.1, by rw [hj _ h2 _ h1.1, h1.2]⟩

theorem memLocalizationAwayS_of_isRestricted (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) {g : PS m CC}
    (hg : MvPowerSeries.IsRestricted r g) : MemLocalizationAwayS L.β r (ik g) := by
  obtain ⟨K, _, h1⟩ := Le_of_restr hg
  exact ⟨K, NLe_of_HLe (HLe_of_Le (additiveForm_apply_zero hβ) h1)⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
