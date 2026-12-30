import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SemidirectHolonomy.Translations

namespace AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
noncomputable section
open AbsoluteGrothendieck.HolonomyTower

theorem classOrbitHolonomy_holds₂ : ClassOrbitHolonomy := by
  intro hH m
  obtain ⟨K, hK, hH⟩ := hH m
  refine ⟨K, hK, ?_⟩
  intro p F Γ B Ω A _ _ _ _ _ V i ζ A0 N bk mul XX tn ed ν hp hV hR hζ hσ hA0 hpA hN hb hbb hk hm hX1 hX2
    hX3 hsum t0 ta he hY hfix hadd hzero hnd hΓ hex σ v hv
  classical
  let G := classSymmetrySubgroup (Γ := Γ) (N i) mul ed tn ν
  let G0 : Subgroup G := translationSymmetrySubgroup (V 0) ζ hζ t0 ta
  have hbij := bijective_supportClassOf_representatives (N := N i) hX1 hX2 hX3
  have : Finite (supportClassQuotient (N i) mul) := Finite.of_surjective _ hbij.2
  let : Fintype (supportClassQuotient (N i) mul) := Fintype.ofFinite _
  let aΩ : MulAction G Ω := MulAction.compHom Ω (tripleProjClasses.comp G.subtype)
  let aA : DistribMulAction G A := DistribMulAction.compHom A (semidirectPermTripleProj.comp G.subtype)
  have sΩ : ∀ (g : G) (y : Ω), g • y = g.1.w y := fun _ _ => rfl
  have sA : ∀ (g : G) (a : A), g • a = g.1.s • a := fun _ _ => rfl
  have hpos : ∀ x y, ed x y → 0 < mul x := by
    intro x y e
    obtain ⟨Y, h1, h2, _⟩ := hY x
    exact lt_of_lt_of_le (Finset.card_pos.2 ⟨y, (h2 y).1 e⟩) h1
  have hex' : ∀ k, k ≤ i → ∀ v ∈ V k, ∃ g ∈ G0, g.1.a = ζ v ∧
      ∀ z, 0 < mul z → g.1.t z - z + bk k v ∈ N k := by
    intro k hki w hw
    obtain ⟨τ, ω, h1, h2, h3⟩ := hex k hki w hw
    have h1' : (⟨ζ w, 1, τ, ω⟩ : semidirectPermTriple A Γ B Ω) ∈ G := by
      show Gd (N i) mul ed tn ν (fun a => (1 : Γ) • a) τ ω
      simpa only [one_smul] using h1
    exact ⟨⟨_, h1'⟩, ⟨rfl, ⟨w, subgroup_chain_le_of_succ_le hV (Nat.zero_le k) hw, rfl⟩, h2⟩, rfl, h3⟩
  have horb : ∀ c : supportClassQuotient (N i) mul,
      (V i).relIndex (V 0) ≤ Nat.card ((fun g : G => g • c) '' (G0 : Set G)) := by
    intro c
    obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c
    refine (semidirectHolonomy_orb G0 (tripleProjPermB.comp G.subtype) (fun z => 0 < mul z) V i N bk (supportClassOf (N i) h) x h
      (fun g z hz => semidirectHolonomy_pos g hz) (fun g g' e => (supportClassOf_eq_iff _ _).1 e) hV hN hb hbb hk
      (fun k hki w hw => ?_) i 0 (zero_add i)).trans ?_
    · obtain ⟨g, g0, _, h3⟩ := hex' k hki w hw
      exact ⟨g, g0, h3⟩
    · rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard (Set.image_mono fun g hg => hg.1)
  obtain ⟨hle, hT⟩ := exists_orbit_representatives_card_le G0 (supportClassMultiplicity hm) m _ hR
    (by rw [← hsum, ← Finset.sum_coe_sort XX]
        exact (hbij.sum_comp (supportClassMultiplicity hm)).symm)
    (fun c => by obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c; exact h)
    (fun g c => by obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c; exact (classPreserving_of_symmetryGroup g).1 x) horb
  have hle' : ∀ x, 0 < mul x → mul x ≤ m := fun x h => hle (supportClassOf (N i) h)
  obtain ⟨τ, ω, hg⟩ := hΓ σ
  obtain ⟨g', g0', ga', _⟩ := hex' 0 (Nat.zero_le i) v hv
  have key := hH p G (supportClassQuotient (N i) mul) Ω A G0 A0 tn (supportClassEdge ed) (fun S => ν (supportClassUnion S)) (fun g => g.1.a) hp
    (G0_normal (V 0) ζ hζ t0 ta hσ) t0 ta (fun g a y => (classPreserving_of_symmetryGroup g).2.2.2.1 a y) ?_ ?_ hT ?_ ?_ ?_ ?_
    (fun g a ha => hA0 g.1.s a ha) ?_ hpA ?_ ?_ ?_ ⟨⟨0, σ, τ, ω⟩, hg⟩ g' g0'
  · have e : ((⟨⟨0, σ, τ, ω⟩, hg⟩ : G) ^ K).1.s = σ ^ K := map_pow (semidirectPermTripleProj.comp G.subtype) _ K
    rw [sA, e] at key
    simpa only [ga'] using key
  · intro g c y
    obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c
    rw [smul_supportClassOf, edge_class_iff he, edge_class_iff he]
    exact (classPreserving_of_symmetryGroup g).2.2.1 x y
  · intro c
    obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c
    obtain ⟨Y, h1, h2, h3⟩ := hY x
    exact ⟨Y, h1.trans (hle' x h), h3 h, fun y => by rw [edge_class_iff he, h2]⟩
  · intro g hg g1 _
    show g.1.a + g.1.s • g1.1.a = _
    rw [hg.1, one_smul]
  · intro g hg g1 _
    rw [sA, hg.1, one_smul]
  · rintro g g1 ⟨_, ⟨w, hw, e⟩, _⟩
    obtain ⟨w', hw', e'⟩ := hσ g.1.s w hw
    obtain ⟨g2, h2, h3, _⟩ := hex' 0 (Nat.zero_le i) w' hw'
    exact ⟨g2, h2, by rw [sA]; simp only [e, e', h3]⟩
  · rintro g hg c y ⟨x, _, _, e⟩
    exact hg.2.2 x y e
  · rintro g ⟨_, ⟨w, hw, e⟩, _⟩ c y ⟨x, h, _, e'⟩ ht
    simp only [e] at ht ⊢
    exact hfix x y w hw e' (hle' x h) ht
  · intro g _ S hS
    exact (congrArg ν (supportClassUnion_smul g S)).trans ((classPreserving_of_symmetryGroup g).2.2.2.2 _ (pre_clN hm hpos hS))
  · intro S S' hS hS' hd
    simp only [supportClassUnion_union]
    exact hadd _ _ (pre_clN hm hpos hS) (pre_clN hm hpos hS') (disjoint_supportClassUnion hd)
  · have h0 : ClN (N i) ed {x | mul x = 0} := by
      rintro x hx x' (e | ⟨y, e, _⟩)
      · exact (hm x x' e).trans hx
      · exact absurd (hpos x y e) (by rw [show mul x = 0 from hx]; exact lt_irrefl 0)
    have h1 := hadd (supportClassUnion (Set.univ : Set (supportClassQuotient (N i) mul))) _
      (pre_clN hm hpos fun _ _ _ _ _ _ => Set.mem_univ _) h0
      (Set.disjoint_left.2 fun x hx hx' => by
        obtain ⟨h, _⟩ := hx
        exact h.ne' hx')
    have h2 : supportClassUnion (Set.univ : Set (supportClassQuotient (N i) mul)) ∪ {x | mul x = 0} = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      rcases Nat.eq_zero_or_pos (mul x) with h | h
      · exact Or.inr h
      · exact Or.inl ⟨h, Set.mem_univ _⟩
    rw [h2, hzero {x | mul x = 0} fun x hx => hx, add_zero] at h1
    show ¬ p ∣ ν (supportClassUnion Set.univ)
    rw [← h1]
    exact hnd

end
end AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
