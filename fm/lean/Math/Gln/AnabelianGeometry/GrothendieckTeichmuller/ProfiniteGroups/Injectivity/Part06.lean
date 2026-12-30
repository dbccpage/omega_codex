import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open K
variable {I J L : Type}

theorem fg_of_range {j : J ↪ I} {k : L ↪ I} (h : Set.range j ⊆ Set.range k) {g g' : G (M I)}
    (e : profinitePathMap (fg k) g = profinitePathMap (fg k) g') : profinitePathMap (fg j) g = profinitePathMap (fg j) g' := by
  choose l hl using fun i => h ⟨i, rfl⟩
  have : j = (⟨l, fun a b t => j.injective (by rw [← hl, ← hl, t])⟩ : J ↪ L).trans k := by
    ext i; exact (hl i).symm
  rw [this, fg_trans, profinitePathMap_comp, profinitePathMap_comp, e]

theorem fg_refl : fg (Function.Embedding.refl I) = ContinuousMap.id _ := by
  ext ⟨a⟩; rfl

theorem fg_symm (e : I ≃ J) : (fg e.symm.toEmbedding).comp (fg e.toEmbedding) = ContinuousMap.id _ := by
  rw [← fg_trans, ← fg_refl]; congr 1; ext i; simp

theorem fg_symm_pt (e : I ≃ J) (a : M J) : fg e.symm.toEmbedding (fg e.toEmbedding a) = a :=
  DFunLike.congr_fun (fg_symm e) a

theorem fg_symm_g (e : I ≃ J) (g : G (M J)) : profinitePathMap (fg e.symm.toEmbedding) (profinitePathMap (fg e.toEmbedding) g) = g := by
  rw [← profinitePathMap_comp, fg_symm, gmap_id_apply]

namespace TowerInjectivity
theorem co_of (p3 : ModuliFrameLemmas.All) : LargeLoopCentraliser := by
  intro _ I _ h3 w a T hT y hy hc e1 e2
  have hu : y ∈ PointPushingSubgroup (some w) a := by
    refine ⟨hy, ?_⟩
    have := fg_of_range (j := Function.Embedding.subtype (· ≠ some w)) (g' := 1) (by
      rintro _ ⟨⟨_ | u, hu⟩, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨u, fun t => hu (congrArg some t)⟩, rfl⟩) (e2.trans (map_one _).symm)
    rwa [map_one] at this
  have hm := ((p3.cu _ a (some w) none (by simp)).1 T hT).2.2.1 1 one_pos y hu (by
    rw [pow_one, hc.eq, mul_inv_cancel_right]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
  have hr : cl {T} ≤ (Hat.lift (zpowersHom _ T)).toMonoidHom.range :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by rintro _ rfl; exact ⟨o, zp_o_eq_self _⟩))
      (isCompact_range (continuous_profinitePow T)).isClosed
  obtain ⟨n, hn⟩ := hr hm
  have hn' : y = zp T n := hn.symm
  obtain ⟨i, k, h1, h2, h4⟩ : ∃ i k : I, i ≠ k ∧ i ≠ w ∧ k ≠ w := by
    have := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card] at h3
    obtain ⟨x, y, z, a1, a2, a3⟩ := Fintype.two_lt_card_iff.1 h3
    by_cases b1 : x = w
    · exact ⟨y, z, a3, b1 ▸ a1.symm, b1 ▸ a2.symm⟩
    by_cases b2 : y = w
    · exact ⟨x, z, a2, b1, b2 ▸ a3.symm⟩
    · exact ⟨x, y, a1, b1, b2⟩
  obtain ⟨⟨χ, hχ⟩, H⟩ := p3.wd.2 I i k i w h1 h2
  have v := (H χ hχ).2 _ _ _ (hT.fg .some)
  have v1 : χ (profinitePathMap (fg .some) T) = o := by rw [v]; simp [cnt, h2, h4, zi, o]
  have := congrArg χ e1
  rw [hn', map_profinitePow, map_profinitePow, v1, generator_profinitePow, map_one] at this
  rw [hn', this, profinitePow_one]

theorem i2_of (p3 : ModuliFrameLemmas.All) : I2 := by
  classical
  intro B wn st i1 I _ h3 a β h w
  obtain ⟨c, -, hc, -, -, -⟩ := st I h3 a
  obtain ⟨p, hp, p1, H⟩ := i1 B wn st I h3 a β h w _ (hc w)
  refine ⟨p, hp, p1, fun g hg => ?_⟩
  let s : Option I ≃ Option I := Equiv.swap none (some w)
  let F := profinitePathMap (fg s.toEmbedding)
  have FF : ∀ g, F (F g) = g := fg_symm_g s
  have aa : fg s.toEmbedding (fg s.toEmbedding a) = a := fg_symm_pt s a
  let u := (profinitePathMap (fg (Function.Embedding.some (α := I)))).comp F
  refine fg_of_range (k := Function.Embedding.some.trans s.toEmbedding) ?_ ?_
  · rintro _ ⟨_ | ⟨v, hv⟩, rfl⟩
    · exact ⟨w, by simp [s]⟩
    · exact ⟨v, by simp [s, Equiv.swap_apply_def, hv]⟩
  rw [fg_trans, profinitePathMap_comp, profinitePathMap_comp]
  change u _ = u _
  have e0 : s.toEmbedding ⁻¹' {none, some w} = {none, some w} := by
    ext t; simp [s, Equiv.swap_apply_eq_iff, or_comm]
  have hx := (hc w).fg s.toEmbedding
  rw [e0] at hx
  obtain ⟨q, hq, q1, d, hd, hdc, e⟩ := hx.split B (ProfiniteFundamentalGroup.map _ hg)
  obtain ⟨c', -, hc', -, -, hg'⟩ := st I h3 (fg s.toEmbedding a)
  have mq : F q ∈ ProfiniteFundamentalGroup a := aa ▸ ProfiniteFundamentalGroup.map _ hq
  have md : F d ∈ ProfiniteFundamentalGroup a := aa ▸ ProfiniteFundamentalGroup.map _ hd
  have eg : g = F q * F d := by rw [← map_mul, ← e]; exact (FF g).symm
  have cd : Commute (F d) (c w) := by have := hdc.map F; rwa [FF] at this
  have uq : u (F q) = 1 := (congrArg _ (FF q)).trans q1
  have k : u (β (F q)) = u (F q) := by
    refine h.gen u u (S := F '' Set.range c') ?_ _ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have t := (hc' i).fg s.toEmbedding
      rw [aa] at t
      have u1 : u (F (c' i)) = 1 := (congrArg _ (FF _)).trans ((hc' i).one B)
      suffices ∃ b, β (F (c' i)) = b * F (c' i) * b⁻¹ by
        obtain ⟨b, hb⟩ := this
        exact ⟨t.mem, by rw [hb, map_mul, map_mul, u1, map_inv]; group⟩
      by_cases hi : i = w
      · rw [hi, e0] at t
        obtain ⟨b, -, hb⟩ := h.cuspCondition₂ w _ t
        exact ⟨b, hi ▸ hb⟩
      obtain ⟨v, v1, v2⟩ : ∃ v : I, v ≠ i ∧ v ≠ w := by
        by_contra! n
        have : (Set.univ : Set I) ⊆ {i, w} := fun v _ => (em (v = i)).imp id (n v)
        have := (Set.ncard_le_ncard this).trans (Set.ncard_pair hi).le
        rw [Set.ncard_univ] at this; omega
      set A := s.toEmbedding ⁻¹' {none, some i} with hA
      have dj : Disjoint A {none, some v} := by
        rw [Set.disjoint_right]
        rintro _ (rfl | rfl) <;> simp [hA, s, Equiv.swap_apply_def, v1, v2, Ne.symm hi]
      have lam : Lam [A, {none, some v}] := by
        intro X hX Y hY
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        exacts [.inl le_rfl, .inr (.inr dj), .inr (.inr dj.symm), .inl le_rfl]
      obtain ⟨⟨o', ho⟩, -⟩ := (p3.ord _).1 _ lam
      obtain ⟨⟨f, hf⟩, -, Hf⟩ := p3.fr _ o' a
      have mA : A ∈ [A, {none, some v}] := by simp
      have mB : ({none, some v} : Set (Option I)) ∈ [A, {none, some v}] := by simp
      have hd' : f A ∈ dec [A, {none, some v}] a f := by
        rw [(p3.tw _ o' _ a f ⟨hf, lam, ho⟩).1]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨A, ⟨ho _ mA, fun X hX => lam X hX A mA⟩, rfl⟩)
      have cm : Commute (f A) (f {none, some v}) := (hd'.2 _ ⟨_, mB, rfl⟩).symm
      have tA := ((Hf f hf).1 _ (ho _ mA)).2
      obtain ⟨p', -, -, H'⟩ := i1 B wn st I h3 a β h v _ ((Hf f hf).1 _ (ho _ mB)).2
      have e1 := H' _ tA.mem cm
      obtain ⟨g0, -, h0⟩ := (B.on _).1 A a
      obtain ⟨b1, m1, r1⟩ := (h0 _).1 t
      obtain ⟨b2, m2, r2⟩ := (h0 _).1 tA
      have r : F (c' i) = (b1 * b2⁻¹) * f A * (b1 * b2⁻¹)⁻¹ := r1.trans (by rw [r2]; group)
      have m := mul_mem m1 (inv_mem m2)
      refine ⟨β (b1 * b2⁻¹) * p' * (b1 * b2⁻¹)⁻¹, ?_⟩
      rw [r, h.mul _ (mul_mem m tA.mem) _ (inv_mem m), h.mul _ m _ tA.mem, h.inv m, e1]; group
    · refine map_mem_closure (f := F) F.continuous (hg' q hq q1) fun y hy => ?_
      have := Subgroup.mem_map_of_mem F.toMonoidHom hy
      rwa [MonoidHom.map_closure] at this
  rw [eg, h.mul _ mq _ md, H _ md cd]
  simp only [map_mul, k, uq]; group
end TowerInjectivity
end PadicSections.GrothendieckTeichmullerTheory
