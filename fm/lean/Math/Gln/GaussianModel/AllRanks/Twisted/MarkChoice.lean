import Gln.GaussianModel.AllRanks.Twisted.Shear

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {G : HaarGroup} [Points G G] [Waves G] {V : Set G} {η : ℝ} {A : Curve k G G} {q : Quad G}

structure ShearData.Bounds (P : ShearData V A q η) (B : Profile G) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ P.D.δ₂
  price : P.D.price * r ≤ P.D.δ₁
  thin : ∀ χ ∈ P.D.S₂, ∀ ξ, χ.profileAtFrequency ξ ≤ B
  parts (j ξ) : (P.D.A j).profileAtFrequency ξ ≤ B

theorem exists_shearData (hV : V ∈ 𝓝 1) {k₀ : SubField k} (rich : k₀.Rich) {T} (t : Whole A q.width T) (p : 0 < η)
    {good : Finset (PhaseProfile G) → Profile G → ℝ → ℝ → Prop} (h : ∀ S B, ∀ r > 0, ∃ᶠ ε in 𝓝[>] 0, good S B r ε) :
    ∃ (P : ShearData V A q η) (B r : _), P.T = T ∧ P.Bounds B r ∧ good P.D.S₂ B r P.D.ε ∧ P.dials.fst.In k₀.toClass ∧ P.dials.snd.In k₀.toClass ∧
      ∑ j, (P.θ j : ℂ) = 0 ∧ ∑ j, (P.θ j : ℂ) ^ 2 = 0 := by
  classical
  have w := q.width_pos
  obtain ⟨K, _, B, ϑ, marks⟩ := exists_marks q.pair q.mass_lt w p
  obtain ⟨δ, z, l⟩ := exists_between (show 0 < min (η / (Fintype.card K + 1)) (1 / 2) by positivity)
  rw [lt_min_iff, lt_div_iff₀' (by positivity)] at l
  obtain ⟨S, m₁, m₂, m₃, m₄⟩ : ∃ S : Finset (PhaseProfile G), (∀ a, B a ∈ S) ∧ (∀ χ ∈ q.pair, ∀ a, χ.turn (ϑ a) ∈ S) ∧ .flat q.ψ ∈ S ∧ .flat q.β ∈ S :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, Finset.eventually_all, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
  obtain ⟨N, mN, cells⟩ := exists_cells hV {χ ∈ S | χ.mass < q.width} (by simp) w z l.2.le
  obtain ⟨N', mN', even, sub⟩ := ((eventually_all.2 fun a => (B a).eventually_even (mul_pos z w)).and (eventually_smallSets_subset.2 mN)).exists_mem_of_smallSets
  obtain ⟨J, _, _, θ, fine, moments⟩ := exists_fine mN'
  obtain ⟨α, F, one, below, cells⟩ := cells J θ fun z => (fine z).imp fun _ m => sub m
  obtain ⟨S₁, ρ, ρ₀, rigid⟩ := exists_rigid V F (fun j ξ => one ▸ Divisor.mass_mono (below j ξ)) w z
  obtain ⟨δ₁, z₁, l₁⟩ := exists_between (show 0 < min (δ / Fintype.card J) (ρ / 6) by positivity)
  rw [lt_min_iff, lt_div_iff₀' (by positivity)] at l₁
  obtain ⟨S₂, δ₂, z₂, c, c₀, 𝒢, m𝒢, link⟩ := exists_links hV S₁ z₁
  obtain ⟨M, bound⟩ := exists_bound (S₁ ∪ S₂)
  obtain ⟨r, r₀, l₂⟩ := exists_between (show 0 < min (δ₁ / c) (min δ₁ δ₂) by positivity)
  rw [lt_min_iff, lt_div_iff₀' c₀] at l₂
  obtain ⟨ε, g, ⟨E, dj, cells⟩, rigid, ε₀⟩ := ((h (S₁ ∪ S₂) (M ⊔ α) r r₀).and_eventually ((cells M).and (rigid.and self_mem_nhdsWithin))).exists
  have mass : (ε • α).mass = ε := by simpa [one] using le_of_lt ε₀
  obtain ⟨d, R, k₁, o, cR, dR⟩ := Dial.exists_fresh J rich T.countable
  obtain ⟨d', R', k₂, o', cR', dR'⟩ := Dial.exists_fresh J rich (T.countable.union cR)
  have cS := T.countable.union (cR.union cR')
  obtain ⟨f, df⟩ := Site.exists_disjoint T.countable cS
  obtain ⟨can, dc⟩ := exists_cancel (E' := ⊥) (bot_lt_iff_ne_bot.2 ((T.move f).K_eq_bot.not.2 (by
    linarith [(t.move f).width, cells.mass, show 0 < ε from ε₀]))) (T.move f).countable (Class.bot _) ((T.move f).on_K E) cS
  rw [Set.disjoint_union_left] at dR'
  let D : Design V q.width δ _ θ := ⟨ε, δ₁, min δ₁ δ₂, c, _, E, F, S₁, S₁ ∪ S₂, cells, mass, ε₀, lt_min z₁ z₂, min_le_left .., l₁.1.le, Finset.subset_union_left,
    fun χ m ξ => Divisor.disjoint_def.2 fun u => (Divisor.disjoint_def.1 (dj.mono_right (show χ.profileAtFrequency ξ ≤ M from fun _ => bound χ m ..)) u).imp_right
      (mul_eq_zero_of_right _), rigid.mono fun ξ h Ω _ _ _ C pl T U U' t u u' d d' n => h pl t u u' d d' fun χ m => by linarith [n χ m, l₁.2], 𝒢, m𝒢,
    fun L Ω _ _ _ _ C pl x w s X Y f _ a b => link pl x w s X Y f trivial (a.mono fun _ h => ⟨h.1, h.2.1.mono Finset.subset_union_right (min_le_right ..),
      h.2.2.mono Finset.subset_union_right (min_le_right ..)⟩) fun χ m => b χ (Finset.mem_union_right _ m)⟩
  refine ⟨⟨J, K, θ, B, ϑ, δ, _, marks, l.1.le, fun a => Finset.mem_filter.2 ⟨m₁ a, ?_⟩, fun χ m a => by simp [m₂ χ m, q.mass_lt χ m],
    by simp only [Finset.mem_filter]; simp [m₃, m₄, Quad.width, q.ψ_pos, q.β_pos], fun a => even a J θ fine, D, T, T.move f, t, t.move f, can, ⟨d, d', R, R', cR.union cR', o, o', dR'.2⟩,
    dR.union_right dR'.1, df.union_right dc.symm⟩, M ⊔ α, r, rfl, ⟨r₀, l₂.2.le, l₂.1.le, fun χ m ξ => le_sup_of_le_left fun _ => bound χ m ..,
    fun j ξ => le_sup_of_le_right (below j ξ)⟩, g, k₁, k₂, moments⟩
  linarith [marks.mass a q.zeros (by simp [Quad.pair]), show q.zeros.mass = _ from PhaseProfile.mass_ripple .., q.ψ_pos]

variable {E Ω Ω' : Lin} [World E] [Tame E] [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {C : Curve Ω G G} {C' : Curve Ω' G G}

structure LiesOver (V : Set G) (A : Curve k G G) (e : SitedFieldEmbedding k Ω) (C : Curve Ω G G) : Prop extends Plain V C where
  whole {w T} : Whole A w T → Whole C w (T.map e)

omit [IsRich k] [Waves G] [IsRich Ω] in
theorem Like.map {Λ : Type} {w δ s F} {X : Λ → k.Sub Unit} {e : SitedFieldEmbedding k Ω} (h : Like A w s δ F X) (a : LiesOver V A e C) : Like C w s δ F (e <| X ·) :=
  h.elim fun _ h => ⟨_, a.whole h.1, by simpa using h.2⟩

theorem ShearData.exists_functions (P : ShearData V A q η) (hV : V ∈ 𝓝 1) (pl : Plain V A) (x : Values E k (cocompact G)) {j : SitedFieldEmbedding k E}
    (ov : ∀ ξ, (x.val ξ).Over j (.id k)) (nj : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), Neutral (j X)) {e : SitedFieldEmbedding k Ω} {e' : SitedFieldEmbedding k Ω'} (a : LiesOver V A e C)
    (a' : LiesOver V A e' C') (thick : ∀ S, ∀ δ > 0, ∃ K : PhaseProfile G → E.Sub Unit, ∀ᶠ ξ in cocompact G, Like A q.width S δ (·.profileAtFrequency ξ) (x.val ξ <| K ·))
    {Z : PhaseProfile G → E.Sub Unit} (oZ : ∀ χ ∈ P.D.S₂, On P.sitesᶜ (Z χ)) (lZ : ∀ᶠ ξ in cocompact G, Like A P.D.ε P.D.S₂ P.D.δ₂ (P.D.ε • ·.profileAtFrequency ξ) (x.val ξ <| Z ·)) :
    ∃ (Y : PhaseProfile G → P.J → E.Sub Unit) (s : _), ∃ δ > 0, (∀ a i, On P.dials.S₁ᶜ (Y (P.B a) i)) ∧
      (∀ᶠ ξ in cocompact G, P.D.Glued C P.sites (nearby C q.width P.sites (P.T.map e) s δ) ξ (e <| x.val ξ <| Z ·) (e <| x.val ξ <| Y · ·)) ∧
      ∀ᶠ ξ in cocompact G, P.D.Glued C' P.sites {P.T.map e'} ξ (e' <| x.val ξ <| Z ·) (e' <| x.val ξ <| Y · ·) := by
  obtain ⟨s, S₁, δ₁, z₁, h₁⟩ := P.D.exists_marks a.toPlain (x.push e) (j := j) (fun ξ => ⟨by simp [(ov ξ).1]⟩) (a.whole P.whole) (a.whole P.whole') P.c P.countable
    Set.subset_union_left P.apart' oZ (lZ.mono fun _ h => h.map a)
  obtain ⟨_, S₂, δ₂, z₂, h₂⟩ := P.D.exists_marks a'.toPlain (x.push e') (j := j) (fun ξ => ⟨by simp [(ov ξ).1]⟩) (a'.whole P.whole) (a'.whole P.whole') P.c P.countable
    Set.subset_union_left P.apart' oZ (lZ.mono fun _ h => h.map a')
  obtain ⟨S, l₁, l₂, mem⟩ : ∃ S, S₁ ≤ S ∧ S₂ ≤ S ∧ ∀ a i, (P.B a).turn (P.θ i) ∈ S :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, eventually_ge_atTop, implies_true, and_self])
  have cO := P.countable.union P.c.countable; have dj := Set.disjoint_union_right.1 P.apart'
  obtain ⟨S', -, δ, z, h⟩ := exists_wide hV pl x P.whole' (fun ψ => nj (P.T'.K ψ)) (fun ξ _ => (ov ξ).1 _) cO
    (fun ψ => j.on (On.compl (P.T'.on_K ψ) (dj.1.union_left P.c.disjoint.symm))) S (lt_min z₁ z₂)
  obtain ⟨K, like⟩ := thick S' δ z
  obtain ⟨R, cR, oR⟩ := exists_sites_finset S K
  obtain ⟨g, d⟩ := Site.exists_disjoint cR cO
  obtain ⟨b, -, w, -⟩ := h (perm g <| K ·) (fun χ m => On.compl (On.image (oR χ m) g) d) (like.mono fun _ ⟨U, u, l⟩ => ⟨_, u.move g, by simpa using l⟩)
  obtain ⟨ex, gl⟩ := h₁ _ (Wide.mono ⟨w.off, w.like.mono fun _ h => h.map a, w.flat⟩ le_rfl l₁ (min_le_left ..))
  obtain ⟨-, gl'⟩ := h₂ _ (Wide.mono ⟨w.off, w.like.mono fun _ h => h.map a', w.flat⟩ le_rfl l₂ (min_le_right ..))
  obtain ⟨c, mt, -⟩ := ex 1 fun _ _ => ⟨cost_sizeBound_le_one _, cost_sizeBound_le_one _⟩
  refine ⟨_, s, δ₁, z₁, fun a i => ?_, gl c mt, (gl' c mt).mono fun ξ ⟨U, u, d, n, k⟩ => ⟨U, u, d, n, fun T m =>
    k T (by rw [show T = _ from m]; exact ⟨a'.whole P.whole, Set.subset_union_left, by simp [z₂.le]⟩)⟩⟩
  have s₁ : P.T.sites ⊆ P.dials.S₁ᶜ := (P.apart.mono_right Set.subset_union_left).subset_compl_right
  have s₂ : P.sitesᶜ ⊆ P.dials.S₁ᶜ := fun s n h => n (.inr (.inl h))
  have s₃ := dj.1.subset_compl_left.trans s₂
  exact Auto.smul_mem (On.mono mt.1 s₂) (Cancel.on_down_of_subset _ (Class.sup _ (Class.inf _ (j.on (On.mono (P.T.on_K _) s₁))
    (On.mono (w.off _ (mem a i)) fun s n => s₂ fun h => n (.inl h))) (j.on (On.mono (P.T.on_D _ _) (Set.union_subset s₁ s₃)))) s₃
    (by simpa only [mapCancel_new] using dj.2.subset_compl_left.trans s₂))

end Grand.Twisted
