import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Function Topology Filter
open GaussianFoundations.Lie (IsLie)

noncomputable section
namespace GeneralLinearForms.Unique.MatchP

theorem t1 (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [h : IsLie H] : T1Space H := by
  obtain ⟨V, m, e⟩ := h.out
  have : (⊥ : Subgroup H).topologicalClosure = ⊥ := e _ fun x hx => by
    have : (1 : H) ⤳ x := specializes_iff_mem_closure.2 (by simpa using hx)
    exact mem_of_mem_nhds (this.symm m)
  refine IsTopologicalGroup.t1Space H ?_
  have c := (⊥ : Subgroup H).isClosed_topologicalClosure
  rwa [this] at c

variable {ι : Type} {G G' : Cpt} {F : ι → G → Prop} {F' : ι → G' → Prop}

theorem symm {f f'} (h : SameFrobeniusEigenvalues F F' f f') : SameFrobeniusEigenvalues F' F f' f := h.mono fun _ e u' u a b k => (e u u' b a k).symm
theorem flip_rel : flip (Rel F F') = Rel F' F :=
  funext₂ fun _ _ => propext ⟨fun h f f' a b t k => (h f' f b a (symm t) k).symm, fun h f f' a b t k => (h f' f b a (symm t) k).symm⟩

theorem half (h : Alike F F') : Half (Rel F F') where
  total g := by
    have : ∃ᶠ x : ι × G × G' in cofinite ×ˢ (𝓝 g ×ˢ ⊤), F x.1 x.2.1 ∧ F' x.1 x.2.2 := frequently_iff.2 fun {U} m => by
      obtain ⟨A, a, B, b, s⟩ := mem_prod_iff.1 m
      obtain ⟨C, c, D, d, s'⟩ := mem_prod_iff.1 b
      obtain ⟨v, ⟨u, o, e⟩, ⟨u', e'⟩, a⟩ := ((h.1.1.2 _ isOpen_interior ⟨g, mem_interior_iff_mem_nhds.2 c⟩).and_eventually (h.2.1.1.and a)).exists
      exact ⟨(v, u, u'), s ⟨a, s' ⟨interior_subset o, d u'⟩⟩, e, e'⟩
    have := frequently_iff_neBot.1 this
    obtain ⟨U, le⟩ := Ultrafilter.exists_le ((cofinite ×ˢ (𝓝 g ×ˢ ⊤)) ⊓ 𝓟 {x : ι × G × G' | F x.1 x.2.1 ∧ F' x.1 x.2.2})
    obtain ⟨g', -, l'⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun x => x.2.2) (by simp)
    have l : Tendsto (fun x : ι × G × G' => x.2.1) U (𝓝 g) := (tendsto_fst.comp tendsto_snd).mono_left (le.trans inf_le_left)
    have l0 : Tendsto (fun x : ι × G × G' => x.1) U cofinite := tendsto_fst.mono_left (le.trans inf_le_left)
    refine ⟨g', fun f f' c c' t k => ?_⟩
    refine tendsto_nhds_unique_of_eventuallyEq ((c.continuous.tendsto _).comp (l.pow k))
      ((c'.continuous.tendsto _).comp (Tendsto.pow (show Tendsto (fun x : ι × G × G' => x.2.2) U (𝓝 g') from l') k)) ?_
    filter_upwards [l0.eventually t, le_principal_iff.1 (le.trans inf_le_right)] with x e m using e _ _ m.1 m.2 k
  conj g g' y r f f' c c' t k := by rw [conj_pow, c.conj]; exact r f f' c c' t k
  pow g g' m r f f' c c' t k := by rw [← pow_mul, ← pow_mul]; exact r f f' c c' t _
  twin f c := by
    obtain ⟨f', c', t⟩ := h.1.2 f c
    exact ⟨f', c', fun g g' r => by simpa using r f f' c c' t 1⟩

end GeneralLinearForms.Unique.MatchP

namespace GeneralLinearForms.Unique
open MatchP

theorem s_match (h3 : St_fin) : St_match := by
  intro ι G G' F F' h
  refine ⟨⟨half h, flip_rel ▸ half h.symm⟩, fun H _ _ _ _ π => ?_⟩
  have := t1 H
  have : IsLie (G'.quot (componentMapKernel π) (isClosed_continuousHomKer π)) :=
    IsLie.of_injective (desc (componentMapKernel π) π le_rfl).toMonoidHom (desc (componentMapKernel π) π le_rfl).continuous (QuotientGroup.kerLift_injective π.toMonoidHom)
  obtain ⟨s, c, sep⟩ := h3 (G'.quot (componentMapKernel π) (isClosed_continuousHomKer π))
  have : ∀ f ∈ s, ∀ᶠ v in cofinite, ∀ u u' g', F v u → F' v u' → Rel F F' u g' → f (proj _ u') = f (proj _ g') := fun f m => by
    obtain ⟨f', c', t⟩ := h.2.2 _ ((c f m).comp (proj (componentMapKernel π)))
    filter_upwards [t] with v e u u' g' a b r
    simpa using (e u' u b a 1).trans (r _ _ c' ((c f m).comp (proj (componentMapKernel π))) (MatchP.symm t) 1)
  filter_upwards [(eventually_all_finset s).2 this] with v e u u' g' a b r
  obtain ⟨y, hy⟩ := isConj_iff.1 (sep _ _ fun f m => e f m u u' g' a b r)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨y, (congrArg (desc (componentMapKernel π) π le_rfl) hy).symm⟩

end GeneralLinearForms.Unique
