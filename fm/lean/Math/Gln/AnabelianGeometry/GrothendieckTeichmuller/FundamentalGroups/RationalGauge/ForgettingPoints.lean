import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge

private theorem two_point_class_unique (a b : M (Fin 2)) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have ha : a.1 1 - a.1 0 ≠ 0 := sub_ne_zero.2 fun h => by simpa using a.2 h
  have hb : b.1 1 - b.1 0 ≠ 0 := sub_ne_zero.2 fun h => by simpa using b.2 h
  refine Quotient.sound (s := affineSetoid (Fin 2)) ⟨(b.1 1 - b.1 0) / (a.1 1 - a.1 0),
    b.1 0 - (b.1 1 - b.1 0) / (a.1 1 - a.1 0) * a.1 0, div_ne_zero hb ha, ?_⟩
  rw [Fin.forall_fin_two]
  constructor
  · ring
  · field_simp
    ring

theorem rationalGaugeClauseSeven_holds : rationalGaugeClauseSeven := by
  intro zl sc I J _ _ a l α β x hl ht z hz hc
  obtain ⟨e, he⟩ := exists_injective_nat J
  let rk : Fin 2 ⊕ J → ℕ := Sum.elim (fun n => n.1) (fun j => 2 + e j)
  have hlt : ∀ (n : Fin 2) (j : J), rk (.inl n) < rk (.inr j) := fun n j => by
    have := n.2
    show n.1 < 2 + e j
    omega
  have hr : ∀ u, u ∉ Set.range (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ J) → ∃ j, u = .inr j := by
    rintro (n | j) h
    · exact (h ⟨n, rfl⟩).elim
    · exact ⟨j, rfl⟩
  refine zl (Fin 2 ⊕ J) (Fin 2) .inl rk (l x) (profinitePathMap l '' (ProfiniteFundamentalGroup x : Set (G (PuncturedLine a)))) ?_ ?_ ?_ ?_ z hz
    (gmap_eq_one_of_const _ (fg .inl (l x)) (fun _ => two_point_class_unique _ _) z) ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact mem_Pi.2 (P.map l (mem_Pi.1 hr))
  · rintro (n | j) (m | k) h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact ((hlt n k).ne h).elim
    · exact ((hlt m j).ne h.symm).elim
    · exact congrArg Sum.inr (he (Nat.add_left_cancel h))
  · intro k u hu
    obtain ⟨j, rfl⟩ := hr u hu
    exact hlt k j
  · intro u hu
    obtain ⟨j, rfl⟩ := hr u hu
    refine ⟨fun n => ⟨.inl n, (hlt n j).le⟩, fun h => by simp at h, fun n => ⟨by simp, ?_⟩⟩
    obtain ⟨t, ht⟩ := ht n j
    obtain ⟨g, hg, hT⟩ := sc I {i // rk i ≤ rk (.inr j)} a
      ((fg (.subtype fun i => rk i ≤ rk (.inr j))).comp l) (fun i => α i.1) (fun i => β i.1)
      ⟨.inr j, le_rfl⟩ ⟨.inl n, (hlt n j).le⟩ t x
      (fun y => by
        obtain ⟨c, h1, h2⟩ := hl y
        refine ⟨forgetConfiguration (.subtype fun i => rk i ≤ rk (.inr j)) c, funext fun i => congrFun h1 i.1, ?_⟩
        rw [ContinuousMap.comp_apply, h2, fg_mk])
      (fun h => by simp at h)
      (fun p q hpq => by
        rw [ht p.1 q.1 (fun h => hpq (Subtype.ext h))]
        simp only [Set.pair_eq_pair_iff, Subtype.ext_iff])
    exact ⟨profinitePathMap l g, ⟨g, hg, rfl⟩, _, 1, one_pos, hT, by rw [pow_one, profinitePathMap_comp]⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hc r hr

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
