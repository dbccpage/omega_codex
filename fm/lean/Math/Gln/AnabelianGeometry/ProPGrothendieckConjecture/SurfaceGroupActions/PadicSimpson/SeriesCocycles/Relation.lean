import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.Construction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SeriesGrowthTranscendence Filter PowerSeries
open scoped Topology

theorem symplectic_cocycle_eq_zero_of_surface_relation {G C : Type} [Group G] [Field C] {h : ℕ} (x : Ix h → G) (hr : rel (x ∘ .inl) (x ∘ .inr) = 1) (ψ c : G → C) (h1 : ψ 1 = 1)
    (H : ∀ a b, ψ (a * b) = ψ a * ψ b ∧ c (a * b) = c a + ψ a * c b) : sy (ψ ∘ x - 1) (c ∘ x) = 0 := by
  let Ψ : G →* C := ⟨⟨ψ, h1⟩, fun a b => (H a b).1⟩
  let φ : G →* kzG C := MonoidHom.mk' (fun a => ⟨Ψ.toHomUnits a, c a⟩) fun a b => kzG.ext (map_mul _ _ _) (H a b).2
  have e : φ (rel (x ∘ .inl) (x ∘ .inr)) = affineTranslationHom (.ofAdd (sy (ψ ∘ x - 1) (c ∘ x))) := by
    rw [map_surface_relator₃, sy, ofAdd_sum, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn, rel]
    congr 2
    funext i
    rw [affineMap_commutator]
    rfl
  rw [hr, map_one] at e
  exact (congrArg kzG.c e).symm

theorem exists_extend_from_openNormalSubgroup {Q A : Type} [Group Q] [TopologicalSpace Q] [Zero A] (O : OpenNormalSubgroup Q) (f : O → A) : ∃ F : Q → A, ∀ a : O, F a = f a := by
  classical
  exact ⟨fun a => if h : a ∈ O then f ⟨a, h⟩ else 0, fun a => dif_pos a.2⟩

theorem seriesCocycleProperties_holds : SeriesCocycleProperties := by
  intro p _ _ _
  refine ⟨0, fun Q _ _ _ _ _ g h S O x hp hs _ => ⟨fun α R M w hR hα hw hy => ?_, fun ψ c z => ?_, fun l c₀ c₁ e₀ e₁ z z' u u' a ha => ?_⟩⟩
  · obtain ⟨l1, l2, -⟩ := homWithValues_apply_generators_and_norm_le O x hp hs α
    have hi := exists_index_eq_p_pow_openSubgroup O hp
    obtain ⟨χ, c, χ1, -, χ0, hx, H⟩ := exists_bounded_series_cocycle hi hs α (fun _ => algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] 1) (fun a => NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α a) R M w hR
      (nonneg_of_series_bounded (hw (.inl ⟨0, by have := hs.1; omega⟩))) hα (by simp) hw hy l1.2.1.domRestrict
      (fun a b => by simpa using (l1.2.2.2 a a.2 b b.2).2) (congrFun l2)
    have k : ∀ a, χ a = 1 := closed_induction_on_positive_words hi hs (isClosed_eq χ1 continuous_const) (fun _ => id) χ0 fun i a ih => by
      rw [((H _).2.1 a).1, ih, (hx i).1, map_one, one_mul]
    obtain ⟨F, hF⟩ := exists_extend_from_openNormalSubgroup O c
    refine ⟨F, funext fun i => (hF _).trans (hx i).2, fun a ha => ?_⟩
    obtain ⟨a1, a2, a3⟩ := H ⟨a, ha⟩
    simp only [← hF, k, one_smul] at a1 a2 a3
    refine ⟨a1, fun b hb => (a2 ⟨b, hb⟩).2, fun δ e => ?_⟩
    have := a3 δ e
    rw [← O.isOpen'.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨a, ha⟩]
    exact this
  · exact symplectic_cocycle_eq_zero_of_surface_relation x hs.2.1 (fun a => ψ a) (fun a => c a) z.2.2.1 fun a b => z.2.2.2 a a.2 b b.2
  · have k := fun a ha => (cocycle_ext_of_eq_on_generators O x hp hs _ _ _ _ z.2.1 z'.2.1 (fun i => ⟨rfl, congrFun u i⟩) a ha).2
    refine ⟨k a ha, sub_eq_zero.1 (cocycle_ext_of_eq_on_generators O x hp hs 1 (c₁ - e₁) 1 0 ⟨continuousOn_const, z.2.2.1.sub z'.2.2.1, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩
      ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (fun i => ⟨rfl, sub_eq_zero.2 (congrFun u' i)⟩) a ha).2⟩
    simp only [Pi.sub_apply, Pi.one_apply, z.2.2.2 a ha b hb, z'.2.2.2 a ha b hb, k b hb]
    ring

theorem seriesCocycleProperties_of_cocyclesWithGivenValues : W0 → CocyclesWithGivenValues → SeriesCocycleProperties := fun _ _ => seriesCocycleProperties_holds
end ProPGrothendieck.PadicSimpsonCocycles
