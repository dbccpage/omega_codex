import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part06

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.TowerInjectivity

def InjectivityIndexProperty (I : Type) : Prop := ∀ (j : Fin 3 ↪ I) (a : M I) (β : G (M I) → G (M I)), Set.MapsTo β (ProfiniteFundamentalGroup a) (ProfiniteFundamentalGroup a) →
  ContinuousOn β (ProfiniteFundamentalGroup a) → (∀ g ∈ ProfiniteFundamentalGroup a, ∀ h ∈ ProfiniteFundamentalGroup a, β (g * h) = β g * β h) →
  (∀ g ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg j) (β g) = profinitePathMap (fg j) g) →
  (∀ u ∉ Set.range j, ∀ w g, IsClusterTwist {u, w} a g → ∃ c ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹) →
  ∃ c ∈ ProfiniteFundamentalGroup a, ∀ g ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹

theorem exists_uniform_conj_of_IsT_conj (B : Base) (st : ST) (i3 : ∀ (I : Type) [Finite I], 3 ≤ Nat.card I → ∀ (a : M (Option I)) β,
    Hy a β → ∃ c ∈ ProfiniteFundamentalGroup a, ∀ g ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹) {I : Type} [Finite I] (ih : InjectivityIndexProperty I) (j : Fin 3 ↪ I)
    (a : M (Option I)) (β : G (M (Option I)) → G (M (Option I))) (h1 : Set.MapsTo β (ProfiniteFundamentalGroup a) (ProfiniteFundamentalGroup a))
    (h2 : ContinuousOn β (ProfiniteFundamentalGroup a)) (h3 : ∀ g ∈ ProfiniteFundamentalGroup a, ∀ h ∈ ProfiniteFundamentalGroup a, β (g * h) = β g * β h)
    (h4 : ∀ g ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg (j.trans .some)) (β g) = profinitePathMap (fg (j.trans .some)) g)
    (h5 : ∀ u ∉ Set.range (j.trans .some), ∀ w g, IsClusterTwist {u, w} a g → ∃ c ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹) :
    ∃ c ∈ ProfiniteFundamentalGroup a, ∀ g ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹ := by
  have n3 : 3 ≤ Nat.card I := by simpa using Nat.card_le_card_of_injective j j.injective
  set f := profinitePathMap (fg (Function.Embedding.some (α := I))) with hf
  have nn : none ∉ Set.range (j.trans Function.Embedding.some) := by rintro ⟨i, ⟨⟩⟩
  have one : β 1 = 1 := by
    have := h3 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have inv : ∀ g ∈ ProfiniteFundamentalGroup a, β g⁻¹ = (β g)⁻¹ := fun g hg => by
    rw [eq_inv_iff_mul_eq_one, ← h3 _ (inv_mem hg) _ hg, inv_mul_cancel, one]
  have cf : ContinuousOn (fun g => f (β g)) (ProfiniteFundamentalGroup a) := f.continuous.comp_continuousOn h2
  have ker : ∀ g ∈ ProfiniteFundamentalGroup a, f g = 1 → f (β g) = 1 := by
    obtain ⟨c, -, hc, -, -, hg⟩ := st I n3 a
    let N : Subgroup (G (M (Option I))) :=
      { carrier := {g | g ∈ ProfiniteFundamentalGroup a ∧ f (β g) = 1}
        one_mem' := ⟨one_mem _, by rw [one, map_one]⟩
        mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by rw [h3 _ hx.1 _ hy.1, map_mul, hx.2, hy.2, one_mul]⟩
        inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [inv _ hx.1, map_inv, hx.2, inv_one]⟩ }
    intro g m e
    refine (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le N).2 ?_)
      ((ProfiniteFundamentalGroup.closed a).isClosed_eq cf continuousOn_const) (hg g m e)).2
    rintro _ ⟨i, rfl⟩
    obtain ⟨b, -, hb⟩ := h5 none nn _ _ (hc i)
    exact ⟨(hc i).mem, by rw [hb, map_mul, map_mul, (hc i).one B, map_inv]; group⟩
  have on : ∀ h ∈ ProfiniteFundamentalGroup (fg .some a), ∃ g ∈ ProfiniteFundamentalGroup a, f g = h := fun h hh => by
    obtain ⟨g, m, e⟩ := B.up _ _ .some a a (mem_Pi.1 hh)
    exact ⟨g, mem_Pi.2 m, e⟩
  choose! s s1 s2 using on
  have key : ∀ g ∈ ProfiniteFundamentalGroup a, f (β (s (f g))) = f (β g) := fun g m => by
    have m' := s1 _ (ProfiniteFundamentalGroup.map (fg .some) m)
    have := ker _ (mul_mem m' (inv_mem m)) (by rw [map_mul, map_inv, s2 _ (ProfiniteFundamentalGroup.map (fg .some) m), mul_inv_cancel])
    rwa [h3 _ m' _ (inv_mem m), inv _ m, map_mul, map_inv, mul_inv_eq_one] at this
  obtain ⟨c, hc, H⟩ := ih j (fg .some a) (fun h => f (β (s h))) (fun h m => ProfiniteFundamentalGroup.map _ (h1 (s1 h m))) (by
      refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (ProfiniteFundamentalGroup a ∩ (fun g => f (β g)) ⁻¹' C),
        ((cf.preimage_isClosed_of_isClosed (ProfiniteFundamentalGroup.closed a) hC).isCompact.image f.continuous).isClosed, ?_⟩
      ext h
      refine ⟨fun ⟨t, m⟩ => ⟨⟨s h, ⟨s1 h m, t⟩, s2 h m⟩, m⟩, ?_⟩
      rintro ⟨⟨g, ⟨m, t⟩, rfl⟩, m'⟩
      exact ⟨by change f (β (s (f g))) ∈ C; rw [key g m]; exact t, m'⟩)
    (fun g m h m' => by
      have := key _ (mul_mem (s1 g m) (s1 h m'))
      rwa [map_mul, s2 g m, s2 h m', h3 _ (s1 g m) _ (s1 h m'), map_mul] at this)
    (fun g m => by
      have := h4 _ (s1 g m)
      rwa [fg_trans, profinitePathMap_comp, profinitePathMap_comp, ← hf, s2 g m] at this)
    (fun u hu w g hg => by
      obtain ⟨g0, -, h0⟩ := (B.on _).1 {some u, some w} a
      have t0 := (h0 g0).2 ⟨1, one_mem _, by group⟩
      have t1 := t0.fg .some
      have e : (Function.Embedding.some (α := I)) ⁻¹' {some u, some w} = {u, w} := by ext; simp
      rw [e] at t1
      obtain ⟨g1, -, k0⟩ := (B.on _).1 {u, w} (fg .some a)
      obtain ⟨b1, m1, r1⟩ := (k0 _).1 hg
      obtain ⟨b2, m2, r2⟩ := (k0 _).1 t1
      have m := mul_mem m1 (inv_mem m2)
      have t2 := t0.conj (mem_Pi.1 (s1 _ m))
      have e2 : f (s (b1 * b2⁻¹) * g0 * (s (b1 * b2⁻¹))⁻¹) = g := by
        rw [map_mul, map_mul, map_inv, s2 _ m, r2, r1]; group
      obtain ⟨b, mb, hb⟩ := h5 (some u) (fun ⟨i, hi⟩ => hu ⟨i, Option.some.inj hi⟩) _ _ t2
      refine ⟨f b, ProfiniteFundamentalGroup.map _ mb, ?_⟩
      have := key _ t2.mem
      rwa [hb, map_mul _ (b * _), map_mul _ b, map_inv, e2] at this)
  have mc := s1 c hc
  obtain ⟨d, hd, H'⟩ := i3 I n3 a (fun g => (s c)⁻¹ * β g * s c)
    { maps := fun g hg => mul_mem (mul_mem (inv_mem mc) (h1 hg)) mc
      cont := (continuousOn_const.mul h2).mul continuousOn_const
      mul := fun g hg k hk => by rw [h3 g hg k hk]; group
      bel := fun g hg => by
        have := H _ (ProfiniteFundamentalGroup.map (fg .some) hg)
        rw [← hf, key g hg] at this
        rw [← hf, map_mul, map_mul, map_inv, s2 c hc, this]; group
      cuspCondition₂ := fun i g hg => by
        obtain ⟨b, mb, e⟩ := h5 none nn _ g hg
        exact ⟨(s c)⁻¹ * b, mul_mem (inv_mem mc) mb, by rw [e]; group⟩ }
  refine ⟨s c * d, mul_mem mc hd, fun g hg => ?_⟩
  calc β g = s c * ((s c)⁻¹ * β g * s c) * (s c)⁻¹ := by group
    _ = _ := by rw [H' g hg]; group

theorem hi_holds : InjectivityInduction := by
  classical
  intro B wn st co i1 i2 i3
  have all : ∀ (n : ℕ) (I : Type) [Finite I], Nat.card I = n → InjectivityIndexProperty I := by
    intro n
    induction n with
    | zero =>
      intro I _ h j
      have := Nat.card_le_card_of_injective j j.injective
      simp [h] at this
    | succ n ih =>
      intro I _ h j a β h1 h2 h3 h4 h5
      by_cases hs : ∀ u, u ∈ Set.range j
      · refine ⟨1, one_mem _, fun g hg => ?_⟩
        have := fg_of_range (j := Function.Embedding.refl I) (fun u _ => hs u) (h4 g hg)
        rw [fg_refl, gmap_id_apply, gmap_id_apply] at this
        rw [this]; group
      obtain ⟨u, hu⟩ := not_forall.1 hs
      let e : Option {i // i ≠ u} ≃ I := Equiv.optionSubtypeNe u
      have hn : Nat.card {i // i ≠ u} = n := by
        have := Nat.card_congr e
        rw [Finite.card_option, h] at this; omega
      let j' : Fin 3 ↪ {i // i ≠ u} := ⟨fun k => ⟨j k, fun t => hu ⟨k, t⟩⟩,
        fun _ _ t => j.injective (congrArg Subtype.val t)⟩
      let F := profinitePathMap (fg e.toEmbedding)
      let F' := profinitePathMap (fg e.symm.toEmbedding)
      have a1 : ∀ g, F' (F g) = g := fg_symm_g e
      have a2 : ∀ g, F (F' g) = g := fg_symm_g e.symm
      have aa := fg_symm_pt e a
      have m' : ∀ g ∈ ProfiniteFundamentalGroup (fg e.toEmbedding a), F' g ∈ ProfiniteFundamentalGroup a := fun g m => aa ▸ ProfiniteFundamentalGroup.map _ m
      have ej : ∀ g, profinitePathMap (fg (j'.trans .some)) (F g) = profinitePathMap (fg j) g := fun g => by
        rw [← profinitePathMap_comp, ← fg_trans]; rfl
      obtain ⟨c, hc, H⟩ := exists_uniform_conj_of_IsT_conj B st (i3 B wn st co i1 i2) (ih _ hn) j' (fg e.toEmbedding a)
        (fun g => F (β (F' g))) (fun g m => ProfiniteFundamentalGroup.map _ (h1 (m' g m)))
        (F.continuous.comp_continuousOn (h2.comp F'.continuous.continuousOn m'))
        (fun g m k mk => by rw [map_mul, h3 _ (m' g m) _ (m' k mk), map_mul])
        (fun g m => by rw [ej, h4 _ (m' g m), ← ej, a2])
        (fun v hv w g hg => by
          have t := hg.fg e.symm.toEmbedding
          have es : e.symm.toEmbedding ⁻¹' {v, w} = {e v, e w} := by ext; simp [Equiv.symm_apply_eq]
          rw [aa, es] at t
          obtain ⟨b, mb, hb⟩ := h5 (e v) (fun ⟨k, hk⟩ => hv ⟨k, e.injective hk⟩) _ _ t
          exact ⟨F b, ProfiniteFundamentalGroup.map _ mb, (congrArg F hb).trans (by rw [map_mul, map_mul, map_inv, a2])⟩)
      refine ⟨F' c, m' c hc, fun g hg => ?_⟩
      have := congrArg F' (H _ (ProfiniteFundamentalGroup.map _ hg))
      rwa [a1, a1, map_mul, map_mul, map_inv, a1] at this
  intro K _ a β h1 h2 h3 h4 h5
  refine all _ _ rfl .inl a β h1.mapsTo h2 h3 h4 ?_
  rintro (k | u) hu w g hg
  · exact absurd ⟨k, rfl⟩ hu
  · exact h5 u (some w) g hg

end PadicSections.GrothendieckTeichmullerTheory.TowerInjectivity
