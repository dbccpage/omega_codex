import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01

noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
section
variable {m : ProfiniteInt₃} {B : Fam} {K L : Type} [Field K] [Field L] [Algebra K L]

private theorem exists_ultrafilter_eventually_of_ev (s : InductionStepSetting m B K L) (h : ∀ Fo, IsFiniteFormSet s.d Fo → Nonempty (At s Fo)) :
    ∃ U : Ultrafilter ((Fo : Set (SurfaceForm₂ K)) × At s Fo), ∀ p, s.BasePointDataPredicateHolds p → ∀ᶠ x in U.toFilter, p x.1 x.2 := by
  let F : Filter ((Fo : Set (SurfaceForm₂ K)) × At s Fo) :=
    { sets := {S | s.BasePointDataPredicateHolds fun Fo a => ⟨Fo, a⟩ ∈ S}
      univ_sets := ⟨∅, ⟨Set.finite_empty, fun _ h => h.elim⟩, fun _ _ _ _ => trivial⟩
      sets_of_superset := fun ⟨F0, h0, h1⟩ hs => ⟨F0, h0, fun Fo a b c => hs (h1 Fo a b c)⟩
      inter_sets := fun ⟨F0, h0, h1⟩ ⟨F1, k0, k1⟩ =>
        ⟨F0 ∪ F1, ⟨h0.1.union k0.1, fun g hg => hg.elim (h0.2 g) (k0.2 g)⟩, fun Fo a b c =>
          ⟨h1 Fo a (Set.subset_union_left.trans b) c, k1 Fo a (Set.subset_union_right.trans b) c⟩⟩ }
  have : F.NeBot := by
    refine ⟨fun hF => ?_⟩
    obtain ⟨F0, h0, h1⟩ := empty_mem_iff_bot.2 hF
    obtain ⟨a⟩ := h F0 h0
    exact h1 F0 h0 subset_rfl a
  exact ⟨Ultrafilter.of F, fun p hp => Ultrafilter.of_le F hp⟩

private theorem finite_ringHom_extensions_complex (s : InductionStepSetting m B K L) : Finite {σ' : L →+* ℂ // σ'.comp (algebraMap K L) = s.σ} := by
  let _ : Algebra K ℂ := s.σ.toAlgebra
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ s.hd.2.1
  refine Finite.of_injective (β := L →ₐ[K] ℂ)
    (fun t => { t.1 with commutes' := fun r => RingHom.congr_fun t.2 r }) fun a b h => ?_
  exact Subtype.ext (RingHom.ext fun x => AlgHom.congr_fun h x)

private theorem exists_option_embedding_pt_eq_inc (ι : L →+* ℂ) {I : Type} (S : I ↪ L) (u : L) (x : PuncturedLine (cf ι S)) (hx : x.1 = ι u) :
    ∃ w : Option I ↪ L, w none = u ∧ (∀ i, w (some i) = S i) ∧ pt ι w = inc _ x := by
  have e : (ι ∘ fun o : Option I => o.elim u S) = fun o : Option I => o.elim x.1 (cf ι S).1 := by
    funext o; cases o
    · exact hx.symm
    · rfl
  have hi := elim_inj _ x
  rw [← e] at hi
  exact ⟨⟨_, hi.of_comp⟩, rfl, fun _ => rfl, congrArg mk (Subtype.ext e)⟩

private theorem exists_embedding_eval_pt_eq (ι : L →+* ℂ) {I J : Type} (S : I ↪ L) (h : J → L[X]) (l : C(PuncturedLine (cf ι S), M J))
    (hl : Rep l (fun z j => (h j).eval₂ ι z.1)) (u : L) (x : PuncturedLine (cf ι S)) (hx : x.1 = ι u) :
    ∃ w : J ↪ L, (∀ j, w j = (h j).eval u) ∧ pt ι w = l x := by
  obtain ⟨a, ha, hl⟩ := hl x
  have e : (ι ∘ fun j => (h j).eval u) = a.1 := by
    funext j
    simp only [ha, hx, Function.comp, eval₂_at_apply]
  have hi := a.2
  rw [← e] at hi
  exact ⟨⟨_, hi.of_comp⟩, fun _ => rfl, hl ▸ congrArg mk (Subtype.ext e)⟩

private theorem tendsto_tr₂ {X I : Type} {F : Filter X} {c d : X → G (M I)} {c' d' : G (M I)}
    (hc : Tendsto c F (𝓝 c')) (hd : Tendsto d F (𝓝 d')) (p : G (M I)) :
    Tendsto (fun x => tr B (c x) (d x) p) F (𝓝 (tr B c' d' p)) :=
  (hd.mul tendsto_const_nhds).mul hc.inv
end

theorem polynomialFamily_h4 : H4 := by
  intro hb hA h1 h2 h3 m B K L _ _ _ s
  obtain ⟨U, hU⟩ := exists_ultrafilter_eventually_of_ev s (hA m B K L s)
  replace h1 := h1 m B K L s
  replace h2 := h2 m B K L s
  replace h3 := h3 m B K L s
  have := finite_ringHom_extensions_complex s
  obtain ⟨⟨σ', hσ⟩, hs⟩ : ∃ t : {σ' : L →+* ℂ // σ'.comp (algebraMap K L) = s.σ},
      ∀ᶠ x in U.toFilter, x.2.σ' = t.1 :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun x => ⟨⟨x.2.σ', x.2.ext⟩, rfl⟩)
  have he : ∀ (I : Type) (b : I ↪ L) (x : (Fo : Set (SurfaceForm₂ K)) × At s Fo),
      ∃ e, (∃ e', x.2.ga b e') → x.2.ga b e := fun I b x =>
    ⟨Classical.epsilon (x.2.ga b), Classical.epsilon_spec⟩
  choose e he using he
  have hγ : ∀ (I : Type) (b : I ↪ L), ∃ γ, Tendsto (e I b) U (𝓝 γ) := fun I b => by
    obtain ⟨γ, -, h⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (e I b)) (by simp)
    exact ⟨γ, h⟩
  choose γ hγ using hγ
  have ga : ∀ (I : Type) [Finite I] (b : I ↪ L), ∀ᶠ x in U.toFilter,
      x.2.ga b (e I b x) ∧ ∀ e', x.2.ga b e' → e I b x = e' := fun I _ b =>
    (hU _ (h1 I b).1).mono fun x hx => ⟨he I b x hx.exists, fun e' h => hx.unique (he I b x hx.exists) h⟩
  refine ⟨σ', γ, hσ, ⟨fun I _ a => ?_, fun I _ a b hab => ?_, fun I J _ j a g hg => ?_⟩, fun I _ b0 b h => ?_, ?_⟩
  · refine (P.closed _ _).mem_of_tendsto (hγ I a) ?_
    filter_upwards [hs, ga I a, hU _ (h1 I a).2.1] with x e1 e2 e3
    exact e1 ▸ e3 _ e2.1
  · refine tendsto_nhds_unique_of_eventuallyEq (hγ I a) (hγ I b) ?_
    filter_upwards [ga I a, ga I b, hU _ ((h2 I a).1 b hab)] with x e1 e2 e3
    exact e1.2 _ ((e3 _).2 e2.1)
  · have : Finite J := Finite.of_injective j j.injective
    refine tendsto_nhds_unique_of_eventuallyEq
      (((profinitePathMap (fg j)).continuous.tendsto _).comp (tendsto_tr₂ (hγ I a) (hγ I a) g))
      (tendsto_tr₂ (hγ J _) (hγ J _) _) ?_
    filter_upwards [ga I a, ga J (j.trans a), hU _ ((h2 I a).2.1 J j)] with x e1 e2 e3
    exact e3 _ _ e1.1 e2.1 g hg
  · refine tendsto_nhds_unique_of_eventuallyEq (hγ I b) tendsto_const_nhds ?_
    filter_upwards [ga I b, hU _ ((h2 I b).2.2 b0 h)] with x e1 e2
    exact e1.2 _ e2
  · intro E hE I J _ _ _ S h hh l l' hl hl' u v x y x' y' hx hy hx' hy' p hp p' hp' hpp
    obtain ⟨wu, u0, u1, u2⟩ := exists_option_embedding_pt_eq_inc s.ι S u x hx
    obtain ⟨wv, v0, v1, v2⟩ := exists_option_embedding_pt_eq_inc s.ι S v y hy
    obtain ⟨zu, a1, a2⟩ := exists_embedding_eval_pt_eq s.ι S h l hl u x hx
    obtain ⟨zv, b1, b2⟩ := exists_embedding_eval_pt_eq s.ι S h l hl v y hy
    subst u0 v0
    rw [hE _ wu wv _ (by rw [u2, v2]; exact P.map _ hp)] at hpp
    rw [hE _ zu zv _ (by rw [a2, b2]; exact P.map _ hp)]
    have hc : IsClosed ((fun q => (profinitePathMap (inc (cf σ' S)) q, profinitePathMap l' q)) '' P x' y') :=
      ((P.compact _ _).image ((profinitePathMap _).continuous.prodMk (profinitePathMap _).continuous)).isClosed
    have := hc.mem_of_tendsto ((tendsto_tr₂ (B := B) (hγ _ wu) (hγ _ wv) (profinitePathMap (inc _) p)).prodMk_nhds
      (tendsto_tr₂ (B := B) (hγ _ zu) (hγ _ zv) (profinitePathMap l p))) (by
        filter_upwards [hs, ga _ wu, ga _ wv, ga _ zu, ga _ zv,
          hU _ (h3 I J S h wu wv zu zv hh (fun i => ⟨u1 i, v1 i⟩) fun j => ⟨a1 j, b1 j⟩)] with t e0 e1 e2 e3 e4 e5
        change t.2.σ' = σ' at e0
        subst e0
        obtain ⟨q, hq, q1, q2⟩ := e5 l l' hl hl' x y x' y' hx hy hx' hy' _ _ _ _ e1.1 e2.1 e3.1 e4.1 p hp
        exact ⟨q, hq, Prod.ext q1.symm q2.symm⟩)
    obtain ⟨q, hq, hq'⟩ := this
    obtain ⟨q1, q2⟩ := Prod.mk.inj hq'
    have : q = p' := (hb.ex I _ x' y').injOn hq hp' (q1.trans hpp)
    rw [← q2, this]

end PadicSections.GrothendieckTeichmullerTheory.X.D
