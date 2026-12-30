import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.PartDimensions.AnnihilatingRelation

namespace AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {h R f : ℕ}

theorem finrank_classPart_le (hU : Uniq_Cut p) (hB : Base_Cut p) (hM : Mul_Cut p) (hT : Th_Cut p) (L0 L1 : LeafModule₂ p CC 0 h R f)
    {r : Fin 1 → ℝ} {μ δ C : ℝ} {q q1 : ℕ} {v : Fin q → Fin R → LeafSeriesFractionField 0 CC} {γ : Fin q → CC}
    {v1 : Fin q1 → Fin R → LeafSeriesFractionField 0 CC} {γ1 : Fin q1 → CC} (hS : ExistsDiscData L0 r) (hS1 : ExistsDiscData L1 r) (hC : Cond L0 μ r)
    (hG : Gens L0 r μ v γ) (hG1 : Gens L1 r μ v1 γ1) (hc : ∀ a, ‖L1.β 0 a - L0.β 0 a‖ ≤ μ)
    (hc' : ∀ i a, r i * ‖L1.β i a - L0.β i a‖ < expConvergenceRadius p) {j : (Fin R → LeafSeriesFractionField 0 CC) → Fin R → LeafSeriesFractionField 0 CC}
    (hj : almostCommutesWithConnection L0 L1 r δ j C) (hco : ∀ S S' : Set CC, (∀ y ∈ S, ∀ c ∈ S', μ < ‖c - y‖) →
      ∀ w ∈ growthVectorSums L1 r μ S, ∀ o ∈ growthVectorSums L0 r μ S', j w - o ∈ L0.W0 → w ∈ L1.W0) (x : CC) :
    Module.finrank (LeafSeriesFractionField 0 CC) (L1.GrowthClassSpan r μ x) ≤ Module.finrank (LeafSeriesFractionField 0 CC) (L0.GrowthClassSpan r μ x) := by
  classical
  have hC1 : Cond L1 μ r := ⟨hC.1, hC.2.1, fun i => i.elim0⟩
  obtain ⟨-, hW, -⟩ := (hT CC 0 h R f L1 r μ hS1 hC1).2 q1 v1 γ1 hG1
  obtain ⟨n0, hn0, hpart⟩ := exists_relation_annihilating_class_part hB hM hT L0 hS hC hG x
  obtain ⟨hh, U, hD⟩ := id hS
  obtain ⟨hh1, U1, hD1⟩ := id hS1
  have hr : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  have hβ := hD.rg.add
  have hβ1 := hD1.rg.add
  obtain ⟨-, -, -, hd, -⟩ := hB CC 0 h R f L1 r hh1 U1 hD1
  have h1 : Module.finrank (LeafSeriesFractionField 0 CC) L1.W0 = 1 := finrank_span_singleton hd
  obtain ⟨n1, a, ha, hn1, hind⟩ := exists_independent_generators_mod_submodule L1.W0 v1 {k | Near (L1.β 0) μ x (γ1 k)}
  have hn2 : Module.finrank (LeafSeriesFractionField 0 CC) (L1.GrowthClassSpan r μ x) ≤ 1 + n1 := by
    rw [hW]; exact hn1.trans (Nat.add_le_add_right h1.le _)
  by_contra hlt
  have hn : n0 < n1 := by omega
  obtain ⟨-, -, ⟨Ξ, hΞ⟩, hu0⟩ := hU CC 0 h L0.β r hD.rg
  have hu1 := ((hU CC 0 h L1.β r hD1.rg).2.2.2 Ξ (representativeSystem_of_close hr hc' hΞ)).2
  have hpos : 0 < (Fintype.piFinset Ξ).card := by
    choose ξ hξ using fun i => (hΞ i 0).exists
    exact Finset.card_pos.mpr ⟨ξ, Fintype.mem_piFinset.mpr fun i => (hξ i).1⟩
  have hos : ∀ t, MemLocalizationAwayS L1.β r (ik (br L1.β t)) := fun t =>
    ⟨1, NLe_of_HLe (by simpa using HLe_ex (β := L1.β) t (gaussLe_one₂ r))⟩
  let u : Fin n1 × Fintype.piFinset Ξ → Fin R → LeafSeriesFractionField 0 CC := fun z => (ik (br L1.β z.2) : LeafSeriesFractionField 0 CC) • v1 (a z.1)
  have hu : ∀ z, IsCocycleWithLocalizedMinors L1 r (u z) := fun z => isCocycleWithLocalizedMinors_smul L1 hr hβ1 (hos _) (isCocycleWithLocalizedMinors_of_mem_growthSpace L1 (hG1.1 _))
  obtain ⟨c, hc1, ⟨z0, hz0⟩, o, ho, hrel⟩ := hpart _ (hu0 Ξ hΞ).1 _ (fun z => j (u z)) (fun z => (hj _ (hu z)).1)
    (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using Nat.mul_lt_mul_of_pos_right hn hpos)
  have hsum := (isCocycleWithLocalizedMinors_sum_and_map_sum L1 hr j (fun ψ h1 => (hj ψ h1).2.1) Finset.univ (fun z => (ik (c z) : LeafSeriesFractionField 0 CC) • u z)
    fun z _ => isCocycleWithLocalizedMinors_smul L1 hr hβ1 (memLocalizationAwayS_of_isRestricted L1 hβ1 (hc1 z)) (hu z)).2
  have hw := hco {y | Near (L0.β 0) μ x y} {y | ¬ Near (L0.β 0) μ x y}
    (fun y hy c hc => lt_of_not_ge fun hle => hc (near_trans_of_additive (hβ 0) hy (near_of_norm_sub_le (hβ 0) hle)))
    (∑ z, (ik (c z) : LeafSeriesFractionField 0 CC) • u z) (AddSubmonoid.sum_mem _ fun z _ => by
      obtain ⟨K, hK⟩ := memLocalizationAwayS_of_isRestricted L1 hβ1 (hc1 z)
      obtain ⟨K', hK'⟩ := hos z.2
      simp only [u, smul_smul]
      exact smul_mem_growthVectorSums L1 hM hS1 hC1 (hr 0) (hG1.1 _) ⟨_, NLe_mul hr hβ1 hK hK'⟩ fun b =>
        near_of_near_of_norm_sub_le hc (near_trans_of_additive (hβ1 0) (ha z.1) (near_add_apply hC.1.le _ b))) o ho
    (by rw [hsum, Finset.sum_congr rfl fun z _ => (hj _ (hu z)).2.2.1 _ (hc1 z)]; exact hrel)
  have h2 := hind (fun k => ∑ t : Fintype.piFinset Ξ, ik (br L1.β t * c (k, t))) (by
    convert hw using 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun t _ => by simp only [u, smul_smul, map_mul, mul_comm]) z0.1
  rw [← map_sum, ← map_zero (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC)] at h2
  have h3 := hu1 (fun t => if ht : t ∈ Fintype.piFinset Ξ then c (z0.1, ⟨t, ht⟩) else 0)
    (fun t ht => by rw [dif_pos ht]; exact hc1 _)
    (by rw [← toFraction_injective₂ h2, ← Finset.sum_coe_sort]; exact Finset.sum_congr rfl fun t _ => by rw [dif_pos t.2])
    z0.2 z0.2.2
  rw [dif_pos z0.2.2] at h3
  exact hz0 h3

end
end AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
