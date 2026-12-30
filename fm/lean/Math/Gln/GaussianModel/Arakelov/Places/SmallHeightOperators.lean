import Gln.GaussianModel.Arakelov.Places.Defs
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology GaussianVarieties.Pascal Function
variable {L : Lin} [World L] {α β ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {ε ε' h h' δ : ℝ}

def IsNearBoundedHeight (ε h : ℝ) (X : L.Sub ι) : Prop := ∃ Y, Bdl Y ∧ dist Y X ≤ ε ∧ ht Y ≤ h

theorem smallHeight_zero_iff {X : L.Sub ι} : IsNearBoundedHeight 0 h X ↔ Bdl X ∧ ht X ≤ h := by simp [IsNearBoundedHeight]

namespace IsNearBoundedHeight
variable {X X' : L.Sub ι} {R : L.Sub (ι ⊕ κ)}

theorem mono : IsNearBoundedHeight ε h X → ε ≤ ε' → h ≤ h' → IsNearBoundedHeight ε' h' X | ⟨Y, b, d, k⟩, l, l' => ⟨Y, b, d.trans l, k.trans l'⟩
theorem neutral (n : Neutral X) : IsNearBoundedHeight 0 0 X := smallHeight_zero_iff.2 ⟨n.1, n.2.le⟩
theorem inf : IsNearBoundedHeight ε h X → IsNearBoundedHeight ε' h' X' → IsNearBoundedHeight (ε + ε') (h + h') (X ⊓ X')
  | ⟨_, b, d, k⟩, ⟨_, b', d', k'⟩ => ⟨_, Bdl.inf b b', (dist_inf_inf ..).trans (add_le_add d d'), (ht_inf_le b b').trans (add_le_add k k')⟩
theorem map (f : Mat ι κ) : IsNearBoundedHeight ε h X → IsNearBoundedHeight ε h (X.map f) | ⟨_, b, d, k⟩ => ⟨_, Bdl.map b, (dist_map_le ..).trans d, (ht_map_le f b).trans k⟩
theorem comap (f : Mat κ ι) : IsNearBoundedHeight ε h X → IsNearBoundedHeight ε h (X.comap f) | ⟨_, b, d, k⟩ => ⟨_, Bdl.comap b, (dist_comap_le ..).trans d, (ht_comap_le f b).trans k⟩

theorem inter {X : κ → L.Sub ι} (c : ∀ k, IsNearBoundedHeight ε h (X k)) : IsNearBoundedHeight (Nat.card κ * ε) (Nat.card κ * h) (inter X) := by
  have := Fintype.ofFinite κ
  choose Y b d k using c
  exact ⟨_, Bdl.inter b, (dist_inter ..).trans (by simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => d a),
    (ht_inter_le b).trans (by simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => k a)⟩

theorem pow {Q : L.Sub Unit} (c : IsNearBoundedHeight ε h Q) (κ : Type) [Finite κ] : IsNearBoundedHeight (Nat.card κ * ε) (Nat.card κ * h) (Q.pow κ) := .inter fun _ => c.comap _
theorem relComp {S : L.Sub (κ ⊕ μ)} (s : IsNearBoundedHeight ε' h' S) (r : IsNearBoundedHeight ε h R) : IsNearBoundedHeight (ε + ε') (h + h') (S.relComp R) := ((r.comap _).inf ((s.comap _).comap _)).map _
theorem relProd {S : L.Sub (μ ⊕ ν)} (r : IsNearBoundedHeight ε h R) (s : IsNearBoundedHeight ε' h' S) : IsNearBoundedHeight (ε + ε') (h + h') (R.relProd S) := (r.comap _).inf (s.comap _)

theorem _root_.Arakelov.Places.graph_diag (u : L.Map Unit Unit) :
    (diag fun _ : κ => u).graph = .inter fun k : κ => u.graph.comap (.pull (Sum.map (fun _ => k) fun _ => k)) := by
  ext x; simp [Lin.Map.mem_graph, funext_iff, GaussianVarieties.Pascal.diag_apply, Unique.forall_iff]

theorem _root_.Arakelov.Places.hasMap_diag {P : Class L} {u : L.Map Unit Unit} (h : P.HasMap u) : P.HasMap (diag fun _ : κ => u) := by
  rw [Class.HasMap, graph_diag]; exact P.inter fun _ => P.comap h

theorem diag {u : L.Map Unit Unit} (c : IsNearBoundedHeight ε h u.graph) (κ : Type) [Finite κ] : IsNearBoundedHeight (Nat.card κ * ε) (Nat.card κ * h) (diag fun _ : κ => u).graph :=
  graph_diag (κ := κ) u ▸ inter fun _ => c.comap _

end IsNearBoundedHeight

def gap (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) (Y : L.Sub κ) : ℝ :=
  rk X + rk Y - 2 * rk (R ⊓ X.prod Y) + 2 * (rk (R ⊓ prod ⊤ ⊥) + rk (R ⊓ prod ⊥ ⊤))

theorem rk_graph_inf (u : L.Map ι κ) (X Y) : rk (u.graph ⊓ prod X Y) = rk (X ⊓ u.preimage Y) := by
  rw [← rk_map_fst_add, show (u.graph ⊓ prod X Y).comap .inr = ⊥ by simp [Lin.Sub.comap_inf], rk_bot, add_zero]
  congr 1; ext; rw [mem_map_fst]; simp

theorem dist_image_eq_rk {u : L.Map ι κ} (i : Injective u) (X Y) : dist (u.image X) Y = rk X + rk Y - 2 * rk (u.graph ⊓ prod X Y) := by
  rw [rk_graph_inf, ← u.rk_image_eq (X ⊓ _) i, u.image_inf_preimage, rk_inf_eq_dist, u.rk_image_eq _ i]; ring

theorem image_inf {u : L.Map ι κ} (i : Injective u) (X Y) : u.image (X ⊓ Y) = u.image X ⊓ u.image Y := by
  rw [← u.image_inf_preimage, u.preimage_image, u.injective_iff.1 i, sup_bot_eq]

theorem image_eq_self {u : L.Map Unit Unit} (i : Injective u) {X} (k : Indep u.graph X) : u.image X = X :=
  eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (diag_mem k m)) (u.rk_image_eq _ i).ge

namespace Conj
variable {X X' Y Y' Z : α → L.Sub Unit} {S : Set Site} {Q Q' : L.Sub Unit}

theorem mono : Conj ε h X Y → ε ≤ ε' → h ≤ h' → Conj ε' h' X Y | ⟨u, i, b, k, d⟩, l, l' => ⟨u, i, b, k.trans l', (d · |>.trans l)⟩
theorem comp (f : β → α) : Conj ε h X Y → Conj ε h (X <| f ·) (Y <| f ·) | ⟨u, i, b, k, d⟩ => ⟨u, i, b, k, fun _ => d _⟩
theorem of_dist (d : ∀ a, dist (X a) (Y a) ≤ ε) : Conj ε 0 X Y :=
  have n : Neutral.HasMap (1 : L.Map Unit Unit) := .one; ⟨1, bijective_id, n.1, n.2.le, by simpa⟩

theorem trans : Conj ε h X Y → Conj ε' h' Y Z → Conj (ε + ε') (h + h') X Z
  | ⟨u, i, b, k, d⟩, ⟨u', i', b', k', d'⟩ => by
    have := smallHeight_zero_iff.1 (((smallHeight_zero_iff.2 ⟨b', k'⟩).relComp (smallHeight_zero_iff.2 ⟨b, k⟩)).mono (add_zero _).le le_rfl)
    rw [← Lin.Map.graph_comp] at this
    exact ⟨u'.comp u, i'.comp i, this.1, this.2, fun a => by grw [Lin.Map.image_comp, dist_triangle _ (u'.image (Y a)), u'.dist_image_le, d, d']⟩

theorem symm : Conj ε h X Y → Conj ε h Y X
  | ⟨u, i, b, k, d⟩ => by
    have := smallHeight_zero_iff.1 ((smallHeight_zero_iff.2 ⟨b, k⟩).comap (.pair .snd .fst))
    rw [← relSymm, ← u.graph_inv i] at this
    refine ⟨u.inv i, (Equiv.ofBijective u i).symm.bijective, this.1, this.2, fun a => ?_⟩
    simpa only [← Lin.Map.image_comp, u.inv_comp, Lin.Map.image_one, dist_comm] using ((u.inv i).dist_image_le ..).trans (d a)

theorem bijective_onMap {L L' : Lin} (φ : Hom L L') {u : L.Map ι κ} (i : Bijective u) : Bijective (φ.onMap u) := by
  simp only [Bijective, Lin.Map.injective_iff, Lin.Map.surjective_iff] at i ⊢
  exact ⟨by simpa using congrArg (φ ·) i.1, by simpa using congrArg (φ ·) i.2⟩

theorem exists_on' (c : Conj ε h X Y) (big : ¬S.Countable) (small : ∃ T ⊆ S, T.Countable ∧ ∀ a, On T (Sum.elim X Y a)) :
    ∃ u : L.Map Unit Unit, On S u.graph ∧ Bijective u ∧ Bdl u.graph ∧ ht u.graph ≤ h ∧ ∀ a, dist (u.image (X a)) (Y a) ≤ ε := by
  classical
  obtain ⟨u, i, b, k, d⟩ := c
  obtain ⟨T, sub, c, o⟩ := small
  obtain ⟨U, c', fix⟩ := Sited.exists_fixed u.graph
  have := c'.to_subtype
  have : Infinite ↥(S \ T) := Set.Infinite.to_subtype fun f => big (f.countable.of_sdiff c)
  obtain ⟨e⟩ : Nonempty (U ↪ ↥(S \ T)) := (nonempty_embedding_nat U).map (·.trans (Infinite.natEmbedding _))
  obtain ⟨g, eq⟩ := Site.exists_extend (c.union c') (f := fun s => if m : s ∈ U ∧ s ∉ T then e ⟨s, m.1⟩ else s) fun s m t n k => by
    dsimp only at k; split_ifs at k with a b b
    exacts [congrArg Subtype.val (e.injective (Subtype.ext k)), ((e ⟨s, a.1⟩).2.2 (by grind)).elim, ((e ⟨t, b.1⟩).2.2 (by grind)).elim, k]
  have same a := On.fixed (g := g) (o a) fun s m => by simp [eq s (.inl m), m]
  refine ⟨(perm g).onMap u, ?_, bijective_onMap _ i, ?_, ?_, fun a => ?_⟩ <;> try rw [← Hom.map_graph]
  · refine On.mono (On.image (S := U) ⟨U, le_rfl, c', fix⟩ g) (Set.image_subset_iff.2 fun s m => ?_)
    simp only [Set.mem_preimage, eq s (.inr m)]; split; exacts [(e _).2.1, sub (by tauto)]
  · exact (subbundle_perm_iff g).2 b
  · exact (ht_perm g b).trans_le k
  have := d a
  rw [← (perm g).dist_eq, Hom.map_image] at this
  exact this.trans_eq' (congrArg₂ dist (congrArg _ (same (.inl a))) (same (.inr a)))

theorem exists_on [Countable α] (c : Conj ε h X Y) (big : ¬S.Countable) (x : ∀ a, On S (X a)) (y : ∀ a, On S (Y a)) :
    ∃ u : L.Map Unit Unit, On S u.graph ∧ Bijective u ∧ Bdl u.graph ∧ ht u.graph ≤ h ∧ ∀ a, dist (u.image (X a)) (Y a) ≤ ε :=
  c.exists_on' big (On.exists_countable_family (ι := fun _ => Unit) (by simp [x, y]))

theorem move (g) : Conj ε h X Y → Conj ε h (perm g <| X ·) (perm g <| Y ·)
  | ⟨u, i, b, k, d⟩ => ⟨(perm g).onMap u, bijective_onMap _ i, by rwa [← Hom.map_graph, subbundle_perm_iff], by rwa [← Hom.map_graph, ht_perm g b],
    fun a => by rw [← Hom.map_image, Emb.dist_eq]; exact d a⟩

end Conj

variable [HasCopies L]

theorem exists_unit {R : L.Sub (ι ⊕ ι)} (c : IsNearBoundedHeight 0 h R) :
    ∃ u : L.Map ι ι, Bijective u ∧ IsNearBoundedHeight 0 h u.graph ∧ exc R u.graph ≤ rk (R ⊓ prod ⊤ ⊥) + rk (R ⊓ prod ⊥ ⊤) := by
  have rich : (constants L).Rich := rich le_rfl
  choose C n i using fun X : L.Sub ι => rich.exists_isCompl (Maass.exchangeable_of_constants_le le_rfl X)
  have zero {X x} (a : x ∈ X) (b : x ∈ C X) : x = 0 := mem_bot.1 ((i X).inf_eq_bot.le ⟨a, b⟩)
  have size X := Maass.rk_add_of_isCompl (i X)
  let R' := R ⊓ prod (C (R.comap .inl)) (C (R.comap .inr))
  have inj {x y} (r : R'.Rel x y) : x = 0 ↔ y = 0 := by
    simp only [R', rel_inf, rel_prod] at r
    exact ⟨fun e => zero (Maass.mem_comap_inr.2 (e ▸ r.1)) r.2.2, fun e => zero (Maass.mem_comap_inl.2 (e ▸ r.1)) r.2.1⟩
  obtain ⟨T, t, iso⟩ := rich.exists_graphIso (Class.bot _) (n (R'.map .fst)) (Class.bot _) (n (R'.map .snd)) bot_le bot_le <| by
    have a := rk_map_fst_add R'; have b := rk_map_snd_add R'
    rw [show R'.comap .inr = ⊥ from bot_unique fun x m => mem_bot.2 ((inj (Maass.mem_comap_inr.1 m)).1 rfl)] at a
    rw [show R'.comap .inl = ⊥ from bot_unique fun x m => mem_bot.2 ((inj (Maass.mem_comap_inl.1 m)).2 rfl)] at b
    linarith [size (R'.map .fst), size (R'.map .snd)]
  let u := Lin.Map.ofGraph (R' ⊔ T) (by rw [Lin.Sub.map_sup, iso.source, (i _).sup_eq_top]) <| bot_unique fun y m => by
    obtain ⟨a, p, b, q, e⟩ := Lin.Sub.mem_sup.1 (Maass.mem_comap_inr.1 m)
    rw [mem_iff_rel] at p q
    have s : (fun i => a (.inl i)) = -fun i => b (.inl i) := funext fun i => eq_neg_of_add_eq_zero_left (congrFun e (.inl i))
    have z := zero (mem_map_fst.2 ⟨_, p⟩) (s ▸ neg_mem (iso.mem_source.2 ⟨_, q⟩))
    rw [neg_eq_zero.1 (s.symm.trans z)] at q
    exact mem_bot.2 (funext fun i => (congrFun e (.inr i)).symm.trans (by simp [congrFun ((inj p).1 z) i, congrFun (mem_bot.1 (iso.mem_slack.2 q)) i]))
  have onto : Surjective u := u.surjective_iff.2 (by simp only [Lin.Map.image, u, Lin.Map.graph_ofGraph, relImage_top, Lin.Sub.map_sup, iso.target, (i _).sup_eq_top])
  have m : Neutral (prod (C (R.comap .inl)) (C (R.comap .inr))) := Class.prod _ (n _) (n _)
  obtain ⟨b, k⟩ := smallHeight_zero_iff.1 c
  refine ⟨u, ⟨(u.injective_iff_surjective rfl).2 onto, onto⟩, ?_, ?_⟩ <;> rw [Lin.Map.graph_ofGraph]
  · exact smallHeight_zero_iff.2 ⟨Bdl.sup (Bdl.inf b m.1) t.1, (ht_sup_neutral (Bdl.inf b m.1) t).trans ((ht_inf_neutral b m).trans k)⟩
  have a : rk (R.comap .inl) ≤ rk (R ⊓ prod ⊤ ⊥) := (rk_map_le .fst _).trans' (rk_mono fun x m => mem_map_fst.2 ⟨0, by simpa using Maass.mem_comap_inl.1 m⟩)
  have b : rk (R.comap .inr) ≤ rk (R ⊓ prod ⊥ ⊤) := (rk_map_le .snd _).trans' (rk_mono fun x m => mem_map_snd.2 ⟨0, by simpa using Maass.mem_comap_inr.1 m⟩)
  refine (excess_mono₃ le_rfl le_sup_left).trans ((excess_inf_le₂ ..).trans ?_)
  grw [excess_self₃, excess_mono₃ le_top le_rfl, excess_of_ge₂ le_top]
  simp only [rk_top, rk_prod, Nat.card_sum, Nat.cast_add]; linarith [size (R.comap .inl), size (R.comap .inr)]

theorem Conj.of_gap {X Y : α → L.Sub Unit} {R} (c : IsNearBoundedHeight ε' h R) (g : ∀ a, gap R (X a) (Y a) ≤ ε) : Conj (ε + 6 * ε') h X Y := by
  obtain ⟨R', b, d, k⟩ := c
  obtain ⟨u, i, c, e⟩ := exists_unit (smallHeight_zero_iff.2 ⟨b, k⟩)
  refine ⟨u, i, (smallHeight_zero_iff.1 c).1, (smallHeight_zero_iff.1 c).2, fun a => ?_⟩
  have near T := abs_le.1 ((abs_rk_sub_le (R' ⊓ T) (R ⊓ T)).trans ((dist_inf_inf ..).trans (add_le_add d (dist_self _).le)))
  have := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl (excess_inf_right_le R' u.graph (prod (X a) (Y a))))
  specialize g a
  rw [dist_image_eq_rk i.1]; rw [gap] at g
  linarith [near (prod ⊤ ⊥), near (prod ⊥ ⊤), near (prod (X a) (Y a))]

theorem Conj.of_maps {X Y : α → L.Sub Unit} {w w' : L.Map Unit ι} {S e₁ e₂ e₃ h₁ h₂ h₃} (i : Injective w) (i' : Injective w') (c : IsNearBoundedHeight e₁ h₁ w.graph)
    (c' : IsNearBoundedHeight e₂ h₂ w'.graph) (s : IsNearBoundedHeight e₃ h₃ S) (g : ∀ a, rk (X a) + rk (Y a) - 2 * rk (S ⊓ prod (w.image (X a)) (w'.image (Y a))) +
      2 * (rk (S ⊓ prod w.range ⊥) + rk (S ⊓ prod ⊥ w'.range)) ≤ ε) : Conj (ε + 6 * (e₃ + (e₁ + e₂))) (h₃ + (h₁ + h₂)) X Y := by
  have j : Injective (w.prod w') := by
    rw [Lin.Map.injective_iff] at *
    have e {ι : Type} [Finite ι] : (⊥ : L.Sub (ι ⊕ ι)) = prod ⊥ ⊥ := by ext; simp [funext_iff]
    rw [Lin.Map.ker, e, Lin.Map.preimage_prod, e]; exact congrArg₂ _ i i'
  have e X Y : rk ((w.prod w').preimage S ⊓ prod X Y) = rk (S ⊓ prod (w.image X) (w'.image Y)) := by
    rw [← Lin.Map.rk_image_eq _ _ j, inf_comm, Lin.Map.image_inf_preimage, Lin.Map.image_prod, inf_comm]
  refine .of_gap (R := (w.prod w').preimage S) ?_ (by simpa only [gap, e, Lin.Map.image_bot] using g)
  rw [Lin.Map.preimage, Lin.Map.graph_prod]
  exact ((s.comap _).inf (c.relProd c')).map _

theorem uncountable_compl {S : Set Site} (s : S.Countable) : ¬Sᶜ.Countable := fun c => Set.not_countable_univ (α := Site) (by simpa using s.union c)

theorem Conj.times [Countable α] {X Y : α → L.Sub Unit} {S Q} (c : Conj ε h X Y) (n : Neutral Q) (s : S.Countable) (q : On S Q) (x : ∀ a, On Sᶜ (X a))
    (y : ∀ a, On Sᶜ (Y a)) : Conj (ε * rk Q) (h * rk Q) (X · ⊓ Q) (Y · ⊓ Q) := by
  obtain ⟨u, o, i, b, k, d⟩ := c.exists_on (uncountable_compl s) x y
  have ind {R : L.Sub (Unit ⊕ Unit)} (o : On Sᶜ R) : Indep R Q := (On.indep_compl q o).symm
  refine (Conj.of_gap (R := u.graph ⊓ Q.pow _) (ε := ε * rk Q) (smallHeight_zero_iff.2 ⟨Bdl.inf b (Bdl.pow n.1), ?_⟩) fun a => ?_).mono (by simp) le_rfl
  · rw [ht_inf_pow b n.1 (ind o), n.2]; nlinarith [rk_nonneg Q]
  have e : u.graph ⊓ Q.pow _ ⊓ prod (X a ⊓ Q) (Y a ⊓ Q) = u.graph ⊓ prod (X a) (Y a) ⊓ Q.pow _ := by ext; simp [Unique.forall_iff]; tauto
  have z X Y : rk (u.graph ⊓ Q.pow _ ⊓ prod X Y) ≤ rk (X ⊓ u.preimage Y) := rk_graph_inf u X Y ▸ rk_mono (inf_le_inf_right _ inf_le_left)
  grw [gap, e, z, z, ← d a, dist_image_eq_rk i.1, rk_inf_pow (ind (Class.inf _ o (Class.prod _ (x a) (y a)))), (On.indep_compl q (x a)).symm.rk_inf,
    (On.indep_compl q (y a)).symm.rk_inf]
  · simp [u.injective_iff.1 i.1]; linarith
  exact rk_nonneg _

theorem Conj.spectators {X : α → L.Sub Unit} {S Q Q'} (n : Neutral Q) (n' : Neutral Q') (r : rk Q = rk Q') (s : S.Countable) (q : On Sᶜ Q) (q' : On Sᶜ Q')
    (x : ∀ a, On S (X a)) : Conj 0 0 (X · ⊓ Q) (X · ⊓ Q') := by
  obtain ⟨u, m, i, e, -⟩ := (rich (F := constants L) le_rfl).exists_auto n n' r
  obtain ⟨u, o, i, b, k, d⟩ := Conj.exists_on (α := Unit) (ε := 0) ⟨u, i, m.1, m.2.le, by simpa⟩ (uncountable_compl s) (fun _ => q) fun _ => q'
  exact ⟨u, i, b, k, fun a => by rw [image_inf i.1, dist_le_zero.1 (d ()), image_eq_self i.1 (On.indep_compl (x a) o).symm, dist_self]⟩

end Arakelov.Places
