import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart05

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set Filter Topology

theorem twist_lemma_of_premises (hTurnC : ClusterTurnsExistAndConjugate) (homotopy_holds : HomotopyStatement) (completionFactA : Cnn) (slc_holds : ConfigurationSlice) :
    TwistsAndCuspLoopsSingleClass := by
  intro I _
  obtain ⟨-, -, hM, -, hL⟩ := completionFactA I
  refine ⟨fun A a => ?_, fun a x => ⟨fun i => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨b, h1, h2⟩ := exists_conf_separated_by_unit_circle A
    obtain ⟨γ, hγ⟩ := (hTurnC I A).1 b 0 1 h1 h2
    have T : Turn A γ := ⟨0, 1, h1, h2, hγ⟩
    obtain ⟨g, hg, H⟩ := exists_loop_conjugates_iff (K := (b : PlaneConfiguration I) × Path b b) (fun k => Turn A k.2)
      (fun k => mk k.1) (fun k => profinitePathMap mk (cls k.2)) (fun k => ⟨_, (gmap_cls_eq_cls_map _ _).symm⟩)
      ⟨b, γ⟩ T (fun k hk => by
        obtain ⟨_, ⟨t, rfl⟩, e⟩ := (hTurnC I A).2 _ _ γ k.2 T hk
        refine ⟨_, P.map mk (cls_mem t), ?_⟩
        simp only [cls, ← map_mul, e]) a
    exact ⟨g, hg, fun g' => by rw [← H, Sigma.exists]; rfl⟩
  · have := (hL a).1
    obtain ⟨b, γ, T⟩ := exists_circ_around_point a i
    obtain ⟨g, hg, H⟩ := exists_loop_conjugates_iff (K := (b : PuncturedLine a) × Path b b)
      (fun k => (∀ l, l ≠ i → ‖k.1.1 - a.1 i‖ < ‖a.1 l - a.1 i‖) ∧ Circ (a.1 i) k.2)
      (fun k => k.1) (fun k => cls k.2) (fun k => ⟨_, rfl⟩)
      ⟨b, γ⟩ T (fun k hk => exists_mul_cls_eq_cls_mul_of_same_side homotopy_holds a _ γ k.2 T.2 hk.2 fun l => by
        by_cases e : l = i
        · left
          rw [e, sub_self, norm_zero, norm_pos_iff, norm_pos_iff, sub_ne_zero, sub_ne_zero]
          exact ⟨fun h => b.2 ⟨i, h.symm⟩, fun h => k.1.2 ⟨i, h.symm⟩⟩
        · exact Or.inr ⟨T.1 l e, hk.1 l e⟩) x
    exact ⟨g, hg, fun g' => by rw [← H, Sigma.exists]; simp only [and_assoc]; rfl⟩
  · have := (hL a).1
    obtain ⟨b, γ, T⟩ := exists_circ_enclosing_all a
    obtain ⟨g, hg, H⟩ := exists_loop_conjugates_iff (K := (b : PuncturedLine a) × Path b b)
      (fun k => (∀ l, ‖a.1 l‖ < ‖k.1.1‖) ∧ Circ 0 k.2)
      (fun k => k.1) (fun k => cls k.2) (fun k => ⟨_, rfl⟩)
      ⟨b, γ⟩ T (fun k hk => exists_mul_cls_eq_cls_mul_of_same_side homotopy_holds a _ γ k.2 T.2 hk.2 fun l => by
        simp only [sub_zero]
        exact Or.inl ⟨T.1 l, hk.1 l⟩) x
    exact ⟨g, hg, fun g' => by
      rw [← H, Sigma.exists]; simp only [and_assoc, Circ, zero_add, sub_zero]; rfl⟩
  · rintro i _ ⟨b, γ, h1, h2, t, ht, rfl⟩
    have : ∀ᶠ r in 𝓝[>] ‖b.1 - a.1 i‖, ∀ k, k ≠ i → r < ‖a.1 k - a.1 i‖ :=
      eventually_all.2 fun k => eventually_all.2 fun hk => nhdsWithin_le_nhds
        (gt_mem_nhds (h1 k hk))
    obtain ⟨r, r1, r2⟩ := (this.and self_mem_nhdsWithin).exists
    have r2 : ‖b.1 - a.1 i‖ < r := r2
    refine ⟨lineToConf a b, γ.map (lineToConf a).continuous, ⟨a.1 i, r, ?_, ?_, fun s => ⟨?_, ?_⟩⟩,
      _, P.map (inc a) ht, ?_⟩
    · rintro _ (rfl | rfl)
      · exact r2
      · change ‖a.1 i - a.1 i‖ < r
        rw [sub_self, norm_zero]; exact (norm_nonneg _).trans_lt r2
    · rintro (_ | k) hk
      · simp at hk
      · exact r1 k (by simpa using hk)
    · rintro _ (rfl | rfl)
      · exact h2 s
      · change a.1 i = _ + _ * (a.1 i - a.1 i)
        simp
    · rintro (_ | k) hk
      · simp at hk
      · rfl
    · rw [map_mul, map_mul, map_inv, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; rfl
  · rintro _ ⟨b, γ, h1, h2, t, ht, rfl⟩
    have : ∀ᶠ r in 𝓝[<] ‖b.1‖, ∀ k, ‖a.1 k‖ < r :=
      eventually_all.2 fun k => nhdsWithin_le_nhds (lt_mem_nhds (h1 k))
    obtain ⟨r, r1, r2⟩ := (this.and self_mem_nhdsWithin).exists
    have k1 : ∀ o ∈ range (some : I → Option I), ‖(lineToConf a b).1 o - 0‖ < r := by
      rintro _ ⟨k, rfl⟩
      rw [sub_zero]; exact r1 k
    have k2 : ∀ o ∉ range (some : I → Option I), r < ‖(lineToConf a b).1 o - 0‖ := by
      rintro (_ | k) hk
      · rw [sub_zero]; exact r2
      · simp at hk
    obtain ⟨δ, hδ⟩ := (hTurnC _ (range some)).1 (lineToConf a b) 0 r k1 k2
    refine ⟨lineToConf a b, δ, ⟨0, r, k1, k2, hδ⟩, _, P.map (inc a) ht, ?_⟩
    have e : profinitePathMap (inc a) (cls γ.symm) = profinitePathMap mk (cls δ) := by
      rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
      refine cls_congr _ _ fun s => Quotient.sound
        ⟨Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)), 0, Complex.exp_ne_zero _, ?_⟩
      rintro (_ | k)
      · refine ((hδ s).2 none (by simp)).trans ?_
        change b.1 = _ * (γ (unitInterval.symm s)).1 + 0
        rw [h2, ← mul_assoc, ← Complex.exp_add, ← mul_add]
        simp [Complex.exp_two_pi_mul_I]
      · refine ((hδ s).1 _ ⟨k, rfl⟩).trans ?_
        change 0 + _ * (a.1 k - 0) = _ * a.1 k + 0
        ring
    rw [← e, cls_symm, map_mul, map_mul, map_inv, map_inv]; group

end PadicSections.GrothendieckTeichmullerTheory.T
