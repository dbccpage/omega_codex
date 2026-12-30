import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.ArtinCoxeter.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open K

theorem laminarCherry_holds : LaminarCherry := by
  intro I _ _ o L hl hi
  obtain ⟨A, ⟨hA, hn⟩, hm⟩ := (Set.toFinite {A : Set I | (A ∈ L ∨ A = Set.univ) ∧
    A.Nontrivial}).exists_minimal ⟨Set.univ, Or.inr rfl, Set.nontrivial_univ⟩
  have iA : Itv o A := hA.elim (hi A) fun e => e ▸ fun _ _ _ _ _ _ _ => trivial
  obtain ⟨u, hu, mu⟩ := Set.exists_min_image A o (Set.toFinite _) hn.nonempty
  obtain ⟨v, hv, mv⟩ := Set.exists_min_image (A \ {u}) o (Set.toFinite _) (hn.exists_ne u)
  have sub : ({u, v} : Set I) ⊆ A := by rintro _ (rfl | rfl); exacts [hu, hv.1]
  refine ⟨u, v, fun e => hv.2 e.symm, fun i h k h' j a b => ?_, fun C hC => ?_⟩
  · by_cases e : j = u
    · exact Or.inl e
    · have : o k ≤ o v := by rcases h' with rfl | rfl; exacts [mu v hv.1, le_rfl]
      exact Or.inr (o.injective ((b.trans this).antisymm (mv j ⟨iA i (sub h) k (sub h') j a b, e⟩)))
  · rcases C.subsingleton_or_nontrivial with s | s
    · by_cases d : Disjoint C {u, v}
      · exact Or.inr (Or.inr d)
      · obtain ⟨x, h1, h2⟩ := Set.not_disjoint_iff.1 d
        exact Or.inl fun y hy => s h1 hy ▸ h2
    · have : AreCompatibleSets C A := hA.elim (hl C hC A) fun e => Or.inl (e ▸ C.subset_univ)
      rcases this with h | h | h
      · exact Or.inr (Or.inl (sub.trans (hm ⟨Or.inl hC, s⟩ h)))
      · exact Or.inr (Or.inl (sub.trans h))
      · exact Or.inr (Or.inr (h.mono_right sub))

theorem baseStarImplication_holds : TeichmullerAuxImplicationC := by
  intro p1 p sa ch m B s
  obtain ⟨un, sa⟩ := sa m B s
  suffices H : ∀ n, ∀ (I : Type) [Finite I], Nat.card I = n → ∀ o L (a : M I) g, Tor o L a g →
      ∃ c ∈ ProfiniteFundamentalGroup a, ∀ A ∈ L, B I (g A) = c * lp (g A) m * c⁻¹ from fun I _ => H _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I _ hn o L a g h
  obtain ⟨f1, -, -, -, f5⟩ := (p.fr I o a).2.2 g h.1
  have hg : ∀ A ∈ L, g A ∈ ProfiniteFundamentalGroup a := fun A hA => (f1 A (h.2.2 A hA)).1
  have hB : ∀ x ∈ ProfiniteFundamentalGroup a, B I x ∈ ProfiniteFundamentalGroup a := fun x hx => mem_Pi.2 ((s.bij I a a).mapsTo (mem_Pi.1 hx))
  by_cases c2 : Nat.card I ≤ 2
  · refine ⟨1, one_mem _, fun A hA => ?_⟩
    have := hg A hA
    rw [(p.on I a a).1 c2, Subgroup.mem_bot] at this
    simp [this, lp, one_profinitePow]
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u, v, uv, iv, cp⟩ := ch I o L h.2.1 h.2.2
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({u, v} : Set I) := by
    by_contra e
    have : ({u, v} : Set I) = Set.univ := Set.eq_univ_of_forall (by simpa only [not_exists, not_not] using e)
    have e2 := Set.ncard_pair uv
    rw [this, Set.ncard_univ] at e2
    omega
  obtain ⟨w, hw⟩ := exists_winding_of_pair_twist p (k := k) uv (fun e => hk (Or.inl e.symm)) (fun e => hk (Or.inr e.symm))
  let j := Function.Embedding.subtype (· ≠ u)
  have T1 : Tor o [{u, v}] a g := ⟨h.1, by
    intro B hB C hC
    rw [List.mem_singleton] at hB hC
    rw [hB, hC]; exact Or.inl subset_rfl, by simpa using iv⟩
  have tx := (f1 _ iv).2
  obtain ⟨x1, -, x3, -⟩ := (p.cu I a u (some v) (by simpa using uv.symm)).1 _ tx
  have dc : ∀ d ∈ dec [{u, v}] a g, Commute (g {u, v}) d := fun d hd => hd.2 _ ⟨_, by simp, rfl⟩
  have cx : ∀ A ∈ L, Commute (g {u, v}) (g A) := fun A hA => dc _ (by
    rw [(p.tw I o _ a g T1).1]
    refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨A, ⟨h.2.2 A hA, ?_⟩, rfl⟩)
    intro C hC
    rw [List.mem_singleton.1 hC]
    rcases cp A hA with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h.symm)])
  obtain ⟨g', hg', e'⟩ := f5 _ j
  obtain ⟨c1, h1, e1⟩ := ih _ (hn ▸ Finite.card_subtype_lt (p := (· ≠ u)) (x := u) (by simp)) _ rfl
    (j.trans o) (L.map (j ⁻¹' ·)) (fg j a) g' ⟨hg', by
      intro A0 hA0 C0 hC0
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA0
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC0
      rcases h.2.1 A hA C hC with h | h | h
      exacts [Or.inl (Set.preimage_mono h), Or.inr (Or.inl (Set.preimage_mono h)),
        Or.inr (Or.inr (h.preimage _))], by
      intro A0 hA0
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA0
      exact fun i hi k hk l => h.2.2 A hA _ hi _ hk _⟩
  obtain ⟨c2, h2, e2⟩ := s.forgetAux I _ j a
  obtain ⟨c3, h3, e3⟩ := s.tw I _ a _ tx
  have x1' : profinitePathMap (fg j) (g {u, v}) = 1 := x1.2
  obtain ⟨d, hd, ed⟩ := (p.tl I _ j o _ a g T1).1 ((profinitePathMap (fg j) c3)⁻¹ * c2 * c1)
    (mul_mem (mul_mem (inv_mem (mem_Pi.2 (P.map _ (mem_Pi.1 h3)))) h2) h1)
    (fun A hA => by rw [List.mem_singleton.1 hA, x1']; exact Commute.one_right _)
  have hc : c3 * d ∈ ProfiniteFundamentalGroup a := mul_mem h3 hd.1
  have ex : (c3 * d)⁻¹ * B I (g {u, v}) * (c3 * d)⁻¹⁻¹ = lp (g {u, v}) m := by
    have := (comm_lp (dc d hd).symm m).eq
    rw [e3]
    calc _ = d⁻¹ * (lp (g {u, v}) m * d) := by group
      _ = _ := by rw [← this]; group
  have ec : profinitePathMap (fg j) (c3 * d) = c2 * c1 := by rw [map_mul, ed]; group
  generalize c3 * d = c at hc ex ec
  refine ⟨c, hc, fun A hA => ?_⟩
  have cl' : IsClosed (ProfiniteFundamentalGroup a : Set (G (M I))) := Subgroup.isClosed_topologicalClosure _
  have hl : lp (g A) m ∈ ProfiniteFundamentalGroup a :=
    mul_mem (mul_mem (profinitePow_mem_of_isClosed _ cl' (hg A hA) m) (profinitePow_mem_of_isClosed _ cl' (hg A hA) m)) (hg A hA)
  have k1 : Commute (c⁻¹ * B I (g A) * c⁻¹⁻¹) (g {u, v}) := by
    have : Commute (c⁻¹ * B I (g A) * c⁻¹⁻¹) (lp (g {u, v}) m) := by
      rw [← ex]; exact ((cx A hA).symm.map (B I)).map (cj c⁻¹)
    apply mul_inv_eq_iff_eq_mul.1
    apply (p1.uni _ m un).1.1
    show lp _ m = lp _ m
    rw [lp_conj, this.mul_inv_cancel]
  have k2 := k1.mul_left (comm_lp (cx A hA) m).symm.inv_left
  have k3 := mul_mem (mul_mem (mul_mem (inv_mem hc) (hB _ (hg A hA))) (inv_mem (inv_mem hc)))
    (inv_mem hl)
  have := x3 1 one_pos _ ⟨k3, by
      show profinitePathMap (fg j) _ = 1
      simp only [map_mul, map_inv, ec, e2 _ (hg A hA), lp_map, e' A (h.2.2 A hA),
        e1 _ (List.mem_map_of_mem hA)]
      group⟩ (by
    rw [pow_one, k2.mul_inv_cancel]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
  rw [← SetLike.mem_coe, ← (p1.zp _ F2 _).2.2.2.2.2.2.2.1] at this
  obtain ⟨z, hz⟩ := this
  have e := congrArg w hz
  rw [map_profinitePow, hw _ _ tx, generator_profinitePow, map_mul, map_mul, map_mul, map_inv w c⁻¹, (profiniteInt_commute _ _).mul_inv_cancel,
    sa I a w _ (hg A hA), map_inv, lp_map, mul_inv_cancel] at e
  rw [e, profinitePow_one] at hz
  rw [← mul_inv_eq_one.1 hz.symm]; group

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
