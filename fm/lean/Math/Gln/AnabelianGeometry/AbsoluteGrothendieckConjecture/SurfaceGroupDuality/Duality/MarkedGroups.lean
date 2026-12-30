import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.MarkedGroupStatement

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_rel_aut {G : Type} [Group G] {g n : ℕ} (f : MulAut G) (s : Gen g n → G) (h : surfaceRelator₄ s = 1) :
    surfaceRelator₄ (f ∘ s) = 1 := by
  have e := congrArg f h
  unfold surfaceRelator₄ at e ⊢
  rw [map_one, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn] at e
  simpa [Function.comp_def] using e

theorem as_bridge : MarkedSurfaceSystemsArePresentations p := by
  intro H0 F _ _ _ _ _ _ ρ hact
  refine ⟨fun σ => ⟨hact.comp (Continuous.prodMk_right σ), Units.isUnit _⟩, ?_, ?_⟩
  · rintro g n α β x s rfl hM
    refine ⟨⟨hM.2.2.1, fun P _ _ hP σ hσ => ?_⟩, fun hm σ => ?_⟩
    · obtain ⟨t, ht, hu⟩ := hM.2.2.2 P hP (fun i => σ (ga i)) (fun i => σ (gb i)) (fun c => σ (gx c)) hσ
      refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ga i), fun i => ht'.2 (gb i),
        fun c => ht'.2 (gx c)⟩⟩
      rintro (i | i | c)
      · exact ht.2.1 i
      · exact ht.2.2.1 i
      · exact ht.2.2.2 c
    · choose e he h1 h2 using hm
      choose t ht using fun c : Fin n => h2 c σ
      refine ⟨t, as_rel_aut _ _ hM.2.2.1, ⟨e, he, h1, ht⟩, fun c => ?_, fun hn => ?_⟩
      · rw [Finset.sum_eq_single c]
        · intro b hb hb'
          exact absurd (Finset.mem_filter.1 hb).2 hb'
        · intro h
          exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩)).elim
      · have := hM.1
        omega
  · rintro g a b s rfl hS
    have hr : surfaceRelator₄ (Sum.elim (fun i => (a i : F)) (Sum.elim (fun i => (b i : F)) Fin.elim0) : Gen g 0 → F) = 1 := by
      have e := congrArg (⊤ : Subgroup F).subtype hS.2.1
      rw [map_one, map_list_prod, List.map_ofFn] at e
      simpa [surfaceRelator₄, Function.comp_def] using e
    refine ⟨⟨hr, fun P _ _ hP σ hσ => ?_⟩, fun hm σ => ?_⟩
    · obtain ⟨t, ht, hu⟩ := hS.2.2 P hP (fun i => σ (ga i)) (fun i => σ (gb i)) (by simpa [surfaceRelator₄] using hσ)
      refine ⟨t.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom,
        ⟨ht.1.comp_continuous (continuous_id.subtype_mk _), ?_⟩, fun t' ht' => ?_⟩
      · rintro (i | i | c)
        · exact ht.2.1 i
        · exact ht.2.2 i
        · exact c.elim0
      · have := hu (t'.comp (⊤ : Subgroup F).subtype) ⟨ht'.1.comp_continuous continuous_subtype_val,
          fun i => ht'.2 (ga i), fun i => ht'.2 (gb i)⟩
        rw [← this]
        rfl
    · exact ⟨as_rel_aut _ _ hr, ⟨Fin.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩,
        fun c => c.elim0, fun _ l l' hl hl' => hm σ l l' hl hl'⟩
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
