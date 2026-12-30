import Mathlib

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open MulAction

theorem sum_card_stabilizer_orbit_eq_card {G Y : Type} [Group G] [Finite G] [MulAction G Y] (x : Y) (A : Finset Y) (hA : ∀ y, y ∈ A ↔ ∃ g : G, g • x = y) :
    ∑ y ∈ A, Nat.card (stabilizer G y) = Nat.card G := by
  have h1 : ∀ y ∈ A, Nat.card (stabilizer G y) = Nat.card (stabilizer G x) := fun y hy => by
    obtain ⟨g, rfl⟩ := (hA y).1 hy
    rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.card_map_of_injective (MulEquiv.injective _)]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, ← Nat.card_congr (orbitProdStabilizerEquivGroup G x), Nat.card_prod]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hA)

theorem stabilizer_smul_ne_bot {G Y : Type} [Group G] [MulAction G Y] {x : Y} (h : stabilizer G x ≠ ⊥) (g : G) : stabilizer G (g • x) ≠ ⊥ := by
  rwa [stabilizer_smul_eq_stabilizer_map_conj, Ne, Subgroup.map_eq_bot_iff_of_injective _ (MulEquiv.injective _)]

theorem sum_card_eq_sum_ncard_mul_card {G Y : Type} [Group G] [Finite G] (s : Y → Subgroup G) (h : {y | s y ≠ ⊥}.Finite) :
    ∑ y ∈ h.toFinset, Nat.card (s y) = ∑ C ∈ (Set.toFinite {C : Subgroup G | C ≠ ⊥}).toFinset, {y | s y = C}.ncard * Nat.card C := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := (Set.toFinite {C : Subgroup G | C ≠ ⊥}).toFinset) (by simp)]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Nat.card C) (fun y hy => by rw [(Finset.mem_filter.1 hy).2]), Finset.sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset]
  congr 2
  ext y
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.coe_filter] at hC ⊢
  exact ⟨fun e => e.2, fun e => ⟨e ▸ hC, e⟩⟩

def equalStabiliserCounts (G Y Y' : Type) [Group G] [MulAction G Y] [MulAction G Y'] : Prop := {y : Y | stabilizer G y ≠ ⊥}.Finite ∧
  {y : Y' | stabilizer G y ≠ ⊥}.Finite ∧ ∀ C ≠ ⊥, {y : Y | stabilizer G y = C}.ncard = {y : Y' | stabilizer G y = C}.ncard

theorem card_le_of_nonfree_orbit_representatives {G Y Y' ι ι' : Type} [Nonempty ι'] [Group G] [Finite G] [MulAction G Y] [MulAction G Y'] (h : equalStabiliserCounts G Y Y') (F : Finset ι) (S : Finset ι')
    (a : ι → Y) (b : ι' → Y') (h1 : ∀ i ∈ F, stabilizer G (a i) ≠ ⊥) (h2 : ∀ i ∈ F, ∀ j ∈ F, ∀ g : G, g • a i = a j → i = j)
    (h3 : ∀ y, stabilizer G y ≠ ⊥ → ∃ j ∈ S, ∃ g : G, g • b j = y) : F.card ≤ S.card := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨f, f', e⟩ := h
  have e1 : ∑ y ∈ f.toFinset, Nat.card (stabilizer G y) = ∑ y ∈ f'.toFinset, Nat.card (stabilizer G y) := by
    rw [sum_card_eq_sum_ncard_mul_card _ f, sum_card_eq_sum_ncard_mul_card _ f']
    exact Finset.sum_congr rfl fun C hC => by rw [e C (by simpa using hC)]
  have e2 : F.card * Nat.card G ≤ ∑ y ∈ f.toFinset, Nat.card (stabilizer G y) := by
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl fun i _ =>
      sum_card_stabilizer_orbit_eq_card (G := G) (a i) (Finset.univ.image fun g : G => g • a i) (by simp), ← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset fun y hy => ?_
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨i, hi, g, rfl⟩ := hy
      exact f.mem_toFinset.2 (stabilizer_smul_ne_bot (h1 i hi) g)
    · intro i hi j hj hij
      refine Finset.disjoint_left.2 fun y hy hy' => hij ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy hy'
      obtain ⟨g, rfl⟩ := hy
      obtain ⟨g', e'⟩ := hy'
      exact h2 i hi j hj (g'⁻¹ * g) (by rw [mul_smul, ← e', inv_smul_smul])
  have e3 : ∑ y ∈ f'.toFinset, Nat.card (stabilizer G y) ≤ S.card * Nat.card G := by
    choose! c hc using h3
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := S) fun y hy => (hc y (f'.mem_toFinset.1 hy)).1, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
    rw [← sum_card_stabilizer_orbit_eq_card (G := G) (b j) (Finset.univ.image fun g : G => g • b j) (by simp)]
    refine Finset.sum_le_sum_of_subset fun y hy => ?_
    obtain ⟨hy', rfl⟩ := Finset.mem_filter.1 hy
    simpa using (hc y (f'.mem_toFinset.1 hy')).2
  exact Nat.le_of_mul_le_mul_right (e2.trans (e1.le.trans e3)) Nat.card_pos

variable {Q : Type} [Group Q]
def isOrbitSet (O : Subgroup Q) [O.Normal] {X Y : Type} [MulAction Q X] [MulAction (Q ⧸ O) Y] (r : X → Y) : Prop := Infinite Y ∧
  Function.Surjective r ∧ (∀ (d : Q) x, r (d • x) = (d : Q ⧸ O) • r x) ∧ ∀ x y, r x = r y → ∃ o ∈ O, o • x = y

theorem stabilizer_quotient_eq_map_of_isOrbitSet {O : Subgroup Q} [O.Normal] {X Y : Type} [MulAction Q X] [MulAction (Q ⧸ O) Y] {r : X → Y} (h : isOrbitSet O r) (x : X) :
    stabilizer (Q ⧸ O) (r x) = (stabilizer Q x).map (QuotientGroup.mk' O) := by
  ext g
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨fun hd => ?_, ?_⟩
  · obtain ⟨o, ho, e⟩ := h.2.2.2 _ _ ((h.2.2.1 d x).trans hd)
    refine ⟨o * d, by rwa [← mul_smul] at e, ?_⟩
    rw [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff o).2 ho, one_mul]; rfl
  · rintro ⟨e, he, h'⟩
    rw [← h', mem_stabilizer_iff, QuotientGroup.mk'_apply, ← h.2.2.1, he]

variable [TopologicalSpace Q]
variable (Q) in
def equalStabiliserCountsAllLevels (X X' : Type) [MulAction Q X] [MulAction Q X'] : Prop := ∀ O : OpenNormalSubgroup Q, ∃ (Y Y' : Type)
  (_ : MulAction (Q ⧸ O.toSubgroup) Y) (_ : MulAction (Q ⧸ O.toSubgroup) Y') (r : X → Y) (r' : X' → Y'),
  isOrbitSet O.toSubgroup r ∧ isOrbitSet O.toSubgroup r' ∧ equalStabiliserCounts (Q ⧸ O.toSubgroup) Y Y'
variable {X X' : Type} [MulAction Q X] [MulAction Q X']

theorem equalStabiliserCountsAllLevels_symm (h : equalStabiliserCountsAllLevels Q X X') : equalStabiliserCountsAllLevels Q X' X := fun O => by
  obtain ⟨Y, Y', _, _, r, r', a, b, c, d, e⟩ := h O
  exact ⟨Y', Y, _, _, r', r, b, a, d, c, fun C hC => (e C hC).symm⟩

variable (Q) in
def meetsNonfreeOrbits (S : Finset X) : Prop := ∀ x, stabilizer Q x ≠ ⊥ → ∃ y ∈ S, ∃ f : Q, f • y = x

variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]

theorem exists_openNormal_not_stabilizer_le (F : Finset X) (h1 : ∀ x ∈ F, stabilizer Q x ≠ ⊥) :
    ∃ O : OpenNormalSubgroup Q, ∀ x ∈ F, ¬ stabilizer Q x ≤ O.toSubgroup := by
  have : ∀ x ∈ F, ∃ d ∈ stabilizer Q x, d ≠ 1 := fun x hx => (Subgroup.bot_or_exists_ne_one _).resolve_left (h1 x hx)
  choose! d hd using this
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (d '' F)ᶜ)
    (F.finite_toSet.image d).isClosed.isOpen_compl (fun ⟨x, hx, e⟩ => (hd x hx).2 e)
  exact ⟨O, fun x hx e => hO (e (hd x hx).1) ⟨x, hx, rfl⟩⟩

theorem card_le_of_meetsNonfreeOrbits (h : equalStabiliserCountsAllLevels Q X X') (S : Finset X') (hS : meetsNonfreeOrbits Q S) (F : Finset X) (h1 : ∀ x ∈ F, stabilizer Q x ≠ ⊥)
    (h2 : ∀ x ∈ F, ∀ y ∈ F, ∀ f : Q, f • x = y → x = y) : F.card ≤ S.card := by
  obtain ⟨O, hO⟩ := exists_openNormal_not_stabilizer_le F h1
  obtain ⟨Y, Y', _, _, r, r', a, b, c⟩ := h O
  have := b.1
  have := b.2.1.nonempty
  refine card_le_of_nonfree_orbit_representatives c F S r r' (fun x hx => ?_) (fun x hx y hy g e => ?_) fun y hy => ?_
  · rw [stabilizer_quotient_eq_map_of_isOrbitSet a, Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hO x hx
  · obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨o, -, e'⟩ := a.2.2.2 _ _ ((a.2.2.1 d x).trans e)
    exact h2 x hx y hy (o * d) (by rwa [mul_smul])
  · obtain ⟨x, rfl⟩ := b.2.1 y
    obtain ⟨z, hz, f, rfl⟩ := hS x fun e => hy (by rw [stabilizer_quotient_eq_map_of_isOrbitSet b, e, Subgroup.map_bot])
    exact ⟨z, hz, f, (b.2.2.1 f z).symm⟩

theorem exists_meetsNonfreeOrbits_card_eq (h : equalStabiliserCountsAllLevels Q X X') (S : Finset X') (hS : meetsNonfreeOrbits Q S) : ∃ F : Finset X, F.card = S.card ∧ meetsNonfreeOrbits Q F := by
  classical
  let N : Set ℕ := {n | ∃ F : Finset X, F.card = n ∧ (∀ x ∈ F, stabilizer Q x ≠ ⊥) ∧ ∀ x ∈ F, ∀ y ∈ F, ∀ f : Q, f • x = y → x = y}
  have hb : BddAbove N := ⟨S.card, by rintro _ ⟨F, rfl, h1, h2⟩; exact card_le_of_meetsNonfreeOrbits h S hS F h1 h2⟩
  obtain ⟨F, e, h1, h2⟩ := Nat.sSup_mem (s := N) ⟨0, ∅, by simp⟩ hb
  obtain ⟨Y, _, _, _, r, _, a, -⟩ := h { toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top }
  have := a.1
  have : Infinite X := .of_surjective r a.2.1
  obtain ⟨F', hF, e'⟩ := Infinite.exists_superset_card_eq F _ (card_le_of_meetsNonfreeOrbits h S hS F h1 h2)
  refine ⟨F', e', fun x hx => ?_⟩
  by_contra! hc
  have hx' : x ∉ F := fun hx' => hc x (hF hx') 1 (one_smul _ _)
  have := le_csSup hb (a := F.card + 1) ⟨insert x F, Finset.card_insert_of_notMem hx', by simpa using ⟨hx, h1⟩, fun y hy z hz f ef => by
    rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz
    · rfl
    · exact absurd (inv_smul_eq_iff.2 ef.symm) (hc z (hF hz) _)
    · exact absurd ef (hc y (hF hy') _)
    · exact h2 y hy' z hz f ef⟩
  omega

theorem le_of_isClosed_of_sup_openNormal_eq {A H : Subgroup Q} (hH : IsClosed (H : Set Q)) (h : ∀ O : OpenNormalSubgroup Q, A ⊔ O.toSubgroup = H ⊔ O.toSubgroup) :
    A ≤ H := fun a ha => by
  by_contra hn
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun q => a * q) ⁻¹' (H : Set Q)ᶜ)
    (hH.isOpen_compl.preimage (by fun_prop)) (by simpa using hn)
  have h1 : a ∈ H ⊔ O.toSubgroup := h O ▸ Subgroup.mem_sup_left ha
  obtain ⟨y, hy, o, ho, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h1
  exact hO (inv_mem ho) (by simpa using hy)

theorem exists_stabilizer_eq_of_meetsNonfreeOrbits (h : equalStabiliserCountsAllLevels Q X X') (hX : ∀ x : X, IsClosed (stabilizer Q x : Set Q)) (hX' : ∀ x : X', IsClosed (stabilizer Q x : Set Q))
    (S : Finset X') (hS : meetsNonfreeOrbits Q S) (x : X) : ∃ y : X', stabilizer Q y = stabilizer Q x := by
  classical
  by_cases hx : stabilizer Q x = ⊥
  · obtain ⟨O, hO⟩ : ∃ O : OpenNormalSubgroup Q, ∀ f, f ∈ O.toSubgroup :=
      ⟨{ toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top }, fun _ => trivial⟩
    obtain ⟨_, Y, _, _, _, r, -, a, -⟩ := h O
    have := a.1
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (S.image r)
    obtain ⟨y, rfl⟩ := a.2.1 w
    refine ⟨y, hx ▸ by_contra fun hy => hw ?_⟩
    obtain ⟨z, hz, f, rfl⟩ := hS y hy
    rw [a.2.2.1, (QuotientGroup.eq_one_iff f).2 (hO f), one_smul]
    exact Finset.mem_image_of_mem r hz
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  let K : OpenNormalSubgroup Q → Set (S × Q) := fun O =>
    {u | stabilizer Q (u.2 • u.1.1) ⊔ O.toSubgroup = stabilizer Q x ⊔ O.toSubgroup}
  have hm : ∀ O O', O ≤ O' → K O ⊆ K O' := fun O O' e u hu => by
    have e' : O.toSubgroup ⊔ O'.toSubgroup = O'.toSubgroup := sup_eq_right.2 e
    have := congrArg (· ⊔ O'.toSubgroup) hu
    simp only [sup_assoc, e'] at this
    exact this
  have hk : ∀ (O : OpenNormalSubgroup Q) (A B : Subgroup Q), A ⊔ O.toSubgroup = B ⊔ O.toSubgroup ↔
      A.map (QuotientGroup.mk' O.toSubgroup) = B.map (QuotientGroup.mk' O.toSubgroup) := fun O A B => by
    rw [Subgroup.map_eq_map_iff, QuotientGroup.ker_mk']
  have hc : ∀ O, IsClosed (K O) := fun O => by
    obtain ⟨_, Y, _, _, _, r, -, a, -⟩ := h O
    have e : K O = Prod.map id QuotientGroup.mk ⁻¹' {u : S × (Q ⧸ O.toSubgroup) | stabilizer (Q ⧸ O.toSubgroup) (u.2 • r u.1.1) =
        (stabilizer Q x).map (QuotientGroup.mk' O.toSubgroup)} := by
      ext u
      refine (hk _ _ _).trans ?_
      rw [← stabilizer_quotient_eq_map_of_isOrbitSet a, a.2.2.1]; rfl
    have := QuotientGroup.discreteTopology O.isOpen
    rw [e]
    exact (isClosed_discrete _).preimage (continuous_id.prodMap QuotientGroup.continuous_mk)
  obtain ⟨O₀, hO⟩ := exists_openNormal_not_stabilizer_le (Q := Q) {x} (by simpa using hx)
  have hn : ∀ O, (K O).Nonempty := fun O => by
    refine Set.Nonempty.mono (hm (O ⊓ O₀) O inf_le_left) ?_
    obtain ⟨Y, Y', _, _, r, r', a, b, c, -, e⟩ := h (O ⊓ O₀)
    have h1 : stabilizer (Q ⧸ (O ⊓ O₀).toSubgroup) (r x) ≠ ⊥ := by
      rw [stabilizer_quotient_eq_map_of_isOrbitSet a, Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact fun e => hO x (by simp) (e.trans (inf_le_right : O ⊓ O₀ ≤ O₀))
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero ((e _ h1).symm.trans_ne
      (Set.ncard_ne_zero_of_mem (a := r x) rfl (c.subset fun y (hy : _ = _) => hy.trans_ne h1)))
    obtain ⟨y, rfl⟩ := b.2.1 w
    have hw' : stabilizer _ (r' y) = stabilizer _ (r x) := hw
    obtain ⟨z, hz, f, rfl⟩ := hS y fun e => h1 (by rw [← hw', stabilizer_quotient_eq_map_of_isOrbitSet b, e, Subgroup.map_bot])
    exact ⟨(⟨z, hz⟩, f), (hk _ _ _).2 (by rw [← stabilizer_quotient_eq_map_of_isOrbitSet a, ← stabilizer_quotient_eq_map_of_isOrbitSet b]; exact hw')⟩
  have : Nonempty (OpenNormalSubgroup Q) := ⟨O₀⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun O O' => ⟨O ⊓ O', hm _ _ inf_le_left, hm _ _ inf_le_right⟩) hn (fun O => (hc O).isCompact) hc
  rw [Set.mem_iInter] at hu
  exact ⟨u.2 • u.1.1, le_antisymm (le_of_isClosed_of_sup_openNormal_eq (hX x) hu) (le_of_isClosed_of_sup_openNormal_eq (hX' _) fun O => (hu O).symm)⟩
end ProPGrothendieck.TowerLevels₃
