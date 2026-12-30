import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Defs
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.PlaneGraphs.Substitution

open Finset Classical

namespace PlaneNet

variable {Λ W J A I : Type} {e γ : ℕ}

abbrev legOrInnerEdgeWireDart : Λ ⊕ Dart W → Dart (Λ ⊕ W) := Sum.elim (.inl ·, false) (Prod.map .inr id)

theorem legOrInnerEdgeWireDart_ne (c : Λ ⊕ Dart W) (l) : legOrInnerEdgeWireDart c ≠ (.inl l, true) := by
  cases c <;> simp [Prod.ext_iff]

variable {leg : J × Fin (e + 1) ≃ Λ ⊕ Dart W} {name : W ⊕ J × I ↪ A}

variable (leg name) in
def glue (j : J) : Dart (Fin (e + 1) ⊕ I) → Dart (Λ ⊕ A) :=
  graft (fun i => renameEdges (name ∘ .inl) (legOrInnerEdgeWireDart (leg (j, i))))
    fun a => .inr (name (.inr (j, a)))

theorem semiconj_glue (j) : (glue leg name j).Semiconj Dart.flip Dart.flip :=
  semiconj_graft _ _

theorem eq_or_joined_legs_of_glue_eq_for_wire {j j' d d'} (same : glue leg name j d = glue leg name j' d') :
    j = j' ∧ d = d' ∨ ∃ i i', d.1 = .inl i ∧ d'.1 = .inl i' ∧ d.2 ≠ d'.2 ∧
      (leg (j, i)).isRight := by
  have apart (j i b p) : (glue leg name j (.inl i, b)).1 ≠ .inr (name (.inr p)) := by
    cases h : leg (j, i) <;> simp [glue, graft, h]
  obtain ⟨⟨i | a, b⟩, i' | a', b'⟩ := d, d'
  case inl.inr => exact absurd congr($same.1) (apart _ _ _ _)
  case inr.inl => exact absurd congr($same.1).symm (apart _ _ _ _)
  case inr.inr => simp_all [glue, graft]
  have ends : leg (j, i) = leg (j', i') ∧ b = b' ∨ b ≠ b' ∧ (leg (j, i)).isRight := by
    simp only [glue, graft] at same
    generalize leg (j, i) = c, leg (j', i') = c' at same ⊢
    obtain ⟨_ | ⟨_, _⟩, _ | ⟨_, _⟩⟩ := c, c' <;> cases b <;> cases b' <;> simp_all
  simpa [and_assoc] using ends

section
variable {V : Type} [Fintype V] {node : V → J} {L : V → List (Dart (Fin (e + 1) ⊕ I))}

variable (leg name node L) in
abbrev gluedList (v : V) : List (Dart (Λ ⊕ A)) := (L v).map (glue leg name (node v))

section
variable (disc : ∀ j, IsDisc (fun v : {v // node v = j} => L v) (legDarts I (e + 1)))
include disc

theorem nodup_dartsOf_gluedList : (dartsOf (gluedList leg name node L)).Nodup := by
  choose simple disjoint using fun j => nodup_dartsOf.1 (disc j).nodup_darts
  have outer (v i) : (.inl i, true) ∉ L v := fun mem =>
    (((disc _).mem_out _).1 (List.mem_ofFn.2 ⟨i, rfl⟩)).2 ⟨⟨v, rfl⟩, mem⟩
  have apart {j j' v v' d d'} (hd : d ∈ L v) (hd' : d' ∈ L v')
      (same : glue leg name j d = glue leg name j' d') : j = j' ∧ d = d' :=
    (eq_or_joined_legs_of_glue_eq_for_wire same).resolve_right (by grind [cases eager Prod, cases Bool])
  refine nodup_dartsOf.2 ⟨fun v => ?once, fun v v' _ mem mem' => ?here⟩
  case once => exact (simple _ ⟨v, rfl⟩).map_on fun _ hd _ hd' same => (apart hd hd' same).2
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 mem
  obtain ⟨d', hd', same⟩ := List.mem_map.1 mem'
  obtain ⟨together, rfl⟩ := apart hd' hd same
  exact congr($(disjoint _ ⟨v, rfl⟩ ⟨v', together⟩ _ hd hd'))

theorem GenusLE.gluedList [Fintype J]
    (h : GenusLE (fun j => .ofFn fun i => legOrInnerEdgeWireDart (leg (j, i))) γ)
    (outer : ∀ l v, (.inl l, true) ∉ gluedList leg name node L v) :
    GenusLE (gluedList leg name node L) γ := by
  intro G _ θ trivial
  let between := θ ∘ Sum.map id (name ∘ .inl)
  let out (j) := List.ofFn fun i => legOrInnerEdgeWireDart (leg (j, i))
  have legs : ∀ d, (∀ j, d ∉ out j) → between d.1 = 1 := by
    rintro ⟨l | a, b⟩ absent
    · exact trivial _ (outer l)
    · obtain ⟨⟨j, i⟩, eq⟩ := leg.surjective (.inr (a, b))
      exact (absent j (List.mem_ofFn.2 ⟨i, by simp [eq]⟩)).elim
  have at_node (j) : conjClass (wordValue between (out j)) ≤
      ∏ v : {v // node v = j}, conjClass (wordValue θ ((L v).map (glue leg name j))) :=
    ((disc j).planar.conjClass_le_prod_graft ..).trans_eq'
      (by simp [wordValue, out, Function.comp_def, between, -List.ofFn_succ])
  calc 1 ≤ (∏ j, conjClass (wordValue between (out j))) * commutators G ^ γ := h between legs
    _ ≤ (∏ j, ∏ v : {v // node v = j}, conjClass (wordValue θ ((L v).map (glue leg name j)))) *
        commutators G ^ γ := by grw [at_node]
    _ = _ := by
        rw [← Fintype.prod_fiberwise node]
        congr! with j _ v
        rw [v.2]

end

end

section
variable [Fintype Λ] {H : Type} {M : H → List (Dart (Fin (e + 1) ⊕ I))}
  (input : ∀ j, ∃ l, leg (j, 0) = .inl l) (discs : FormsDiscs M)
include input discs

theorem isDisc_at_node {V : Type} [Fintype V] {node : V → J} {u : V → H}
    (closes : Closes (gluedList leg name node (M ∘ u)) (univ.1.map (.inl ·, false))) (j) :
    IsDisc (fun v : {v // node v = j} => M (u v)) (legDarts I (e + 1)) := by
  obtain ⟨l, eq⟩ := input j
  let all := dartsOf (gluedList leg name node (M ∘ u))
  let here := dartsOf fun v : {v // node v = j} => M (u v)
  have count (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      here.count d = all.count (glue leg name j d) := by
    have only (j' d') : glue leg name j d = glue leg name j' d' ↔ j' = j ∧ d = d' := by
      grind [eq_or_joined_legs_of_glue_eq_for_wire]
    have at_vertex (v) :
        (Multiset.ofList (gluedList leg name node (M ∘ u) v)).count (glue leg name j d) =
          if node v = j then (Multiset.ofList (M (u v))).count d else 0 := by
      simp only [← Multiset.map_coe, Multiset.count_map, only]
      split_ifs with at_j <;> simp [at_j, Multiset.count_eq_card_filter_eq]
    calc here.count d
        = ∑ v : {v // node v = j}, (Multiset.ofList (M (u v))).count d := Multiset.count_sum' ..
      _ = ∑ v, if node v = j then (Multiset.ofList (M (u v))).count d else 0 := by
          rw [← sum_filter, sum_subtype (p := (node · = j)) _ mem_filter_univ]
      _ = all.count (glue leg name j d) := by
          simp only [all, dartsOf, Multiset.count_sum', at_vertex]
  let legs : Multiset (Dart (Λ ⊕ A)) := univ.1.map (.inl ·, false)
  have same (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      excess Dart.flip here d = excess Dart.flip legs (glue leg name j d) := by
    rw [← closes, excess_flip, excess_flip, count d hd, count d.flip hd, semiconj_glue]
  have inner (a b) : excess Dart.flip here (.inr a, b) = 0 :=
    (same _ (by simp)).trans (by simp [legs, excess_flip, glue, graft, Dart.flip])
  have root := calc excess Dart.flip here (.inl 0, false)
    _ = excess Dart.flip legs (.inl l, false) := by
        simpa [glue, graft, eq] using same (.inl 0, false) (by simp)
    _ = 1 := by simp [legs, excess_flip, Dart.flip, Multiset.count_map, Multiset.filter_eq]
  exact discs.disc _ (fun v : {v // node v = j} => u v) ⟨inner, root⟩

theorem formsMaps_gluedList [Fintype J] {S : Type} (node : S → J) (site : S → H)
    (genus : GenusLE (fun j => .ofFn fun i => legOrInnerEdgeWireDart (leg (j, i))) γ) :
    FormsMaps (gluedList leg name node (M ∘ site)) γ := by
  intro V _ u closes
  have disc := isDisc_at_node (node := node ∘ u) (u := site ∘ u) input discs closes
  have once : (dartsOf (gluedList leg name (node ∘ u) (M ∘ site ∘ u))).Nodup :=
    nodup_dartsOf_gluedList disc
  exact ⟨once, genus.gluedList disc fun l =>
    not_exists.1 ((closes.unpaired_iff once (.inl l, false)).2 ⟨rfl, rfl⟩).2⟩

end

namespace VertexModel

variable {B D R : Type} [CommRing R] [Fintype J] {ι : B ↪ D} {𝒟 : VertexModel (Fin (e + 1) ⊕ I) D}

variable (ι) in
def HasLegDataIn (s : 𝒟.Site) : Prop :=
  ∀ i a, ((.inl i, false), a) ∈ 𝒟.lettersAt s → a ∈ Set.range ι

variable (leg name ι 𝒟) in
noncomputable abbrev glued : VertexModel (Λ ⊕ A) D where
  Site := Σ _ : J, Subtype (HasLegDataIn (𝒟 := 𝒟) ι)
  lettersAt s := (𝒟.lettersAt s.2).map (.map (glue leg name s.1) id)
  lettersAt_ne_nil s := by simp [lettersAt_ne_nil]

theorem darts_glued : (glued leg name ι 𝒟).darts = gluedList leg name (·.1) (𝒟.darts ·.2) := by
  simp [funext_iff, darts, gluedList]

variable (leg) in
abbrev nodeData (x : Λ → B) (y : W → B) (j : J) (i : Fin (e + 1)) : B :=
  (legOrInnerEdgeWireDart (leg (j, i))).1.elim x y

variable [Fintype Λ] {x : Λ → B} {φ : J → Finset (Subtype (HasLegDataIn (𝒟 := 𝒟) ι))}

theorem sigma_mem_configurations_glued [Fintype W] {y}
    (hφ : ∀ j, (φ j).map (.subtype _) ∈ 𝒟.configurations (legLetters (ι ∘ nodeData leg x y j))) :
    univ.sigma φ ∈ (glued leg name ι 𝒟).configurations (legLetters (ι ∘ x)) := by
  let f (j) : _ × D → _ := Prod.map (glue leg name j) id
  have comm (j) : (f j).Semiconj flipLetter flipLetter :=
    fun c => Prod.ext (semiconj_glue j c.1) rfl
  let ends (j) := (legLetters (ι ∘ nodeData leg x y j)).map (f j)
  have node (j) : excess flipLetter ((φ j).1.bind fun s => (glued leg name ι 𝒟).lettersAt ⟨j, s⟩) =
      excess flipLetter (ends j) := by
    simpa [Multiset.map_bind, Multiset.bind_map] using!
      excess_map_eq (comm j) (mem_configurations.1 (hφ j))
  let port (c : Λ ⊕ Dart W) := (renameEdges (name ∘ .inl) (legOrInnerEdgeWireDart c), ι ((legOrInnerEdgeWireDart c).1.elim x y))
  have wires : excess flipLetter (univ.1.map (port ∘ .inr)) = 0 := by
    simpa using excess_map_eq (f := port ∘ .inr) (σ := Dart.flip) (τ := flipLetter) (m := univ.1)
      (o := 0) (fun _ => rfl) (by simp [funext_iff, excess_flip])
  have ends_eq (j) : ends j = univ.1.map fun i => port (leg (j, i)) := by
    simp [ends, dartLabelMultiset, port, f, glue, graft, Prod.map, renameEdges, -Fin.univ_val_map]
  have ports := calc ∑ j, ends j
    _ = (univ.1.map leg).map port := by
        rw [← univ_product_univ, product_val]
        simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map, ends_eq]
        rfl
    _ = univ.1.map (port ∘ .inr) + legLetters (ι ∘ x) := by
        rw [Multiset.map_univ_val_equiv, ← univ_disjSum_univ, val_disjSum, Multiset.disjSum]
        simp only [Multiset.map_add, Multiset.map_map]
        exact add_comm ..
  rw [mem_configurations, PairsUp]
  calc _ = ∑ j, excess flipLetter (ends j) := by
        simp only [← node, ← map_sum]
        exact congrArg _ (sum_sigma ..)
    _ = excess flipLetter (legLetters (ι ∘ x)) := by rw [← map_sum, ports, map_add, wires, zero_add]

variable [Nonempty D] (input : ∀ j, ∃ l, leg (j, 0) = .inl l) (discs : FormsDiscs 𝒟.darts)
  (maps : FormsMaps (glued leg name ι 𝒟).darts γ)
include input discs maps

theorem wire_exists_node_configurations_of_sigma_mem
    (hφ : univ.sigma φ ∈ (glued leg name ι 𝒟).configurations (legLetters (ι ∘ x))) :
    ∃ y, ∀ j, (φ j).map (.subtype _) ∈ 𝒟.configurations (legLetters (ι ∘ nodeData leg x y j)) := by
  let site (j) (v : {v : univ.sigma φ // v.val.1 = j}) : 𝒟.Site := v.val.val.2
  have disc : ∀ j, IsDisc (𝒟.darts <| site j ·) (legDarts I _) :=
    isDisc_at_node (name := name) input discs <| by
      simpa only [darts_glued] using! closes_of_mem_configurations hφ
  have listed (j) : univ.1.map (site j) = ((φ j).map (.subtype _)).1 := by
    have injective : (site j).Injective := fun v v' same => by
      ext : 2
      exact Sigma.ext (v.2.trans v'.2.symm) (heq_of_eq (Subtype.ext same))
    exact ((univ.nodup.map injective).ext (Finset.nodup _)).2 (by simp [site])
  obtain ⟨η, inside, outside⟩ := maps.exists_edge_data hφ
  let datum (j a) := η (glue leg name j (a, false)).1
  have data (j) (s) (hs : s ∈ φ j) (c) (hc : c ∈ 𝒟.lettersAt s) : c.2 = datum j c.1.1 :=
    calc c.2 = η (glue leg name j c.1).1 := inside ⟨j, s⟩ (by simpa) _ (List.mem_map_of_mem hc)
      _ = _ := congrArg η (fst_apply_eq_of_semiconj_flip (semiconj_glue j) c.1)
  have mem (j) : (φ j).map (.subtype _) ∈ 𝒟.configurations (legLetters (datum j ∘ .inl)) :=
    mem_configurations_of_eq_filter <| HasEdgeData.dartLabelMultiset_eq _ (listed j)
      ⟨datum j, Multiset.forall_mem_map_iff.2 (data j), fun _ => rfl⟩ (disc j).toIsCombinatorialMap
  have wire (a) : η (.inr (name (.inl a))) ∈ Set.range ι := by
    obtain ⟨⟨j, i⟩, eq⟩ := leg.surjective (.inr (a, false))
    obtain ⟨_, hs, shown⟩ := exists_mem_lettersAt_leg (mem j) i
    obtain ⟨s, -, rfl⟩ := mem_map.1 hs
    have bit : datum j (.inl i) ∈ Set.range ι := s.2 i _ shown
    simpa [datum, glue, eq] using bit
  choose y hy using wire
  have legs (j) : ι ∘ nodeData leg x y j = datum j ∘ .inl := funext fun i => by
    cases h : leg (j, i) <;> simp [nodeData, datum, glue, graft, h, hy, outside]
  exact ⟨y, fun j => legs j ▸ mem j⟩

theorem partitionFunction_glued [Fintype W] [Fintype B] (t : 𝒟.Site → R) :
    (glued leg name ι 𝒟).partitionFunction (t ·.2) (legLetters (ι ∘ x)) =
      ∑ y, ∏ j, 𝒟.partitionFunction t (legLetters (ι ∘ nodeData leg x y j)) := by
  have kept {δ K} (hK : K ∈ 𝒟.configurations (legLetters (ι ∘ δ))) :
      (K.subtype (HasLegDataIn ι)).map (.subtype _) = K := by
    obtain ⟨η, inside, outside⟩ := discs.formsMaps.exists_edge_data hK
    exact subtype_map_of_mem fun s hs i a mem => ⟨δ i, ((inside s hs _ mem).trans (outside i)).symm⟩
  simp only [partitionFunction, prod_univ_sum, sum_sigma']
  refine .symm (sum_bij (fun p _ => univ.sigma fun j => (p.2 j).subtype _) ?maps ?injective ?onto
    ?terms) <;> simp only [mem_sigma, Fintype.mem_piFinset, mem_univ, true_and, Sigma.forall]
  case maps => exact fun y φ hφ => sigma_mem_configurations_glued fun j => (kept (hφ j)).symm ▸ hφ j
  case terms =>
    intro y φ hφ
    simp only [prod_sigma, ← prod_map _ (.subtype _) t, kept (hφ _),
      ← Function.Embedding.subtype_apply]
  case onto =>
    intro K hK
    obtain ⟨φ, rfl⟩ : ∃ φ, univ.sigma φ = K := ⟨fun j => {s | ⟨j, s⟩ ∈ K}, by simp [Finset.ext_iff]⟩
    obtain ⟨y, hy⟩ := wire_exists_node_configurations_of_sigma_mem input discs maps hK
    exact ⟨⟨y, _⟩, hy, by simp +contextual [Finset.ext_iff]⟩
  intro y φ hφ y' φ' hφ' same
  obtain rfl : φ = φ' := funext fun j => by
    rw [← kept (hφ j), ← kept (hφ' j)]
    exact congrArg _ (Finset.ext fun s => by simpa using Finset.ext_iff.1 same ⟨j, s⟩)
  have data (j) : ι ∘ nodeData leg x y j = ι ∘ nodeData leg x y' j := funext fun i => by
    obtain ⟨s, hs, shown⟩ := exists_mem_lettersAt_leg (hφ j) i
    obtain ⟨η, inside, outside⟩ := discs.formsMaps.exists_edge_data (hφ' j)
    exact (inside s hs _ shown).trans (outside i)
  refine congrArg (Sigma.mk · φ) (funext fun a => ?_)
  obtain ⟨⟨j, i⟩, eq⟩ := leg.surjective (.inr (a, false))
  simpa [nodeData, eq] using congrFun (data j) i

end VertexModel

end PlaneNet
