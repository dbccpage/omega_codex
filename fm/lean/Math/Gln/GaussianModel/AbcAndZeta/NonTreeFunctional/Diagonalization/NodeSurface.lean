import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Gluing
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.PatchReplacement
import Gln.ForMathlib.Circuit.WitnessCounting
later_mathlib

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

open Weight

variable {k ρ e Q w : ℕ} {C : Type}

abbrev NodeBit (ρ : ℕ) (C : Type) (w : ℕ) := Fin ρ ⊕ (C × Fin w) × Bool

def nodeBitEquivWireDart (δ : C → Node k) :
    Node k × NodeBit ρ C w ≃ Node k × Fin ρ ⊕ Dart (Node k × C × Fin w) where
  toFun x := x.2.map (x.1, ·) fun (c, b) => ((x.1 + if b then δ c.1 else 0, c), b)
  invFun := Sum.elim (Prod.map id .inl) fun ((j, c), b) =>
    (j - if b then δ c.1 else 0, .inr (c, b))
  left_inv := by rintro ⟨_, _ | _⟩ <;> simp
  right_inv := by rintro (_ | _) <;> simp

def nodeInput (δ : C → Node k) (x : Node k → Bits ρ) (y : Node k × C × Fin w → Bool) (j : Node k) :
    NodeBit ρ C w → Bool :=
  Sum.elim (x j) fun (c, b) => y (j + if b then δ c.1 else 0, c)

theorem exists_equiv_ofFn_eq {α : Type} [Fintype α] [Nonempty α] {l : List α} (mem : ∀ a, a ∈ l)
    (length_eq : l.length = card α) : ∃ (e : ℕ) (ε : Fin (e + 1) ≃ α), List.ofFn ε = l := by
  have bijective : l.get.Bijective := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun a => List.get_of_mem (mem a), by simpa⟩
  obtain _ | ⟨a, l⟩ := l
  · simp at mem
  · exact ⟨_, .ofBijective _ bijective, List.ofFn_get _⟩

variable [Fintype C] {δ : C → Node k}

theorem exists_segmentFamilies (δ : C → Node k) (hρ : 0 < ρ) (few : card C ≤ Q) :
    ∃ (e : ℕ) (ε : Fin (e + 1) ≃ NodeBit ρ C w), (∃ i, ε 0 = .inl i) ∧
      GenusLE (fun j => .ofFn fun i => legOrInnerEdgeWireDart (nodeBitEquivWireDart δ (j, ε i))) (2 ^ k * Q) := by
  obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_one.2 hρ
  let word (c s) : List (NodeBit (ρ + 1) C w) := .ofFn fun l => .inr ((c, l), s)
  let pair (c) := word c false ++ (word c true).reverse
  let order := .ofFn .inl ++ univ.toList.flatMap pair
  have length_eq : order.length = card (NodeBit (ρ + 1) C w) := by
    simp [order, pair, word]
    ring
  have mem_order (a) : a ∈ order := by
    rcases a with _ | ⟨_, _ | _⟩ <;> simp [order, pair, word, -List.ofFn_succ]
  obtain ⟨e, ε, hε : .ofFn ε = order⟩ := exists_equiv_ofFn_eq mem_order length_eq
  have first : ε 0 = .inl 0 := by simpa [order] using congr(($hε).head?)
  refine ⟨e, ε, ⟨0, first⟩, fun G _ θ trivial => ?_⟩
  let port (j x) := legOrInnerEdgeWireDart (nodeBitEquivWireDart (ρ := ρ + 1) (w := w) δ (j, x))
  let g (j) := wordValue θ (.ofFn (port j ∘ ε))
  let h (j c) := wordValue θ (.ofFn fun l => (.inr (j, c, l), false))
  have inputs (j) : wordValue θ ((List.ofFn .inl).map (port j)) = 1 :=
    wordValue_eq_one <| List.forall_mem_map.2 <| List.forall_mem_ofFn_iff.2 fun l =>
      trivial (.inl (j, l), true) (by simp [legOrInnerEdgeWireDart_ne, -List.ofFn_succ])
  have pair_eq (j c) : wordValue θ ((pair c).map (port j)) = h j c * (h (j + δ c) c)⁻¹ := by
    simp only [pair, word, h, ← wordValue_reverse_map_flip, ← wordValue_append]
    simp [port, nodeBitEquivWireDart, Function.comp_def, Dart.flip]
  have g_eq (j) : g j = (univ.toList.map fun c => h j c * (h (j + δ c) c)⁻¹).prod := by
    simp only [g, ← List.map_ofFn (g := port j), hε, order, List.map_append, List.map_flatMap,
      wordValue_append, inputs, one_mul, wordValue_flatMap, pair_eq]
  have inverse (j) : conjClass (g j)⁻¹ ≤ ∏ c, conjClass (h (j + δ c) c) * conjClass (h j c)⁻¹ := by
    grw [g_eq, List.prod_inv_reverse, conjClass_prod_le, List.map_reverse, List.prod_reverse,
      List.map_map, List.map_map, prod_map_toList]
    gcongr with c
    simpa using conjClass_mul_le (h (j + δ c) c) (h j c)⁻¹
  have received : ∏ j, ∏ c, conjClass (h (j + δ c) c) = ∏ j, ∏ c, conjClass (h j c) := by
    rw [prod_comm, prod_comm (γ := Node k)]
    exact prod_congr rfl fun c _ => Equiv.prod_comp (.addRight _) fun j => conjClass (h j c)
  calc 1 ≤ ∏ j, conjClass (g j) * conjClass (g j)⁻¹ :=
        one_le_prod' fun j _ => by simpa using conjClass_mul_le (g j) (g j)⁻¹
    _ ≤ (∏ j, conjClass (g j)) * ∏ j, ∏ c, conjClass (h j c) * conjClass (h j c)⁻¹ := by
        grw [inverse]
        simp only [prod_mul_distrib, received, le_rfl]
    _ ≤ (∏ j, conjClass (g j)) * commutators G ^ (2 ^ k * Q) := by
        grw [conjClass_mul_conjClass_inv_le, ← few]
        · simp [pow_mul']
        · exact one_le_commutators

theorem exists_translate_glue_eq {I : Type} [Fintype I] (δ : C → Node k)
    (ε : Fin (e + 1) ≃ NodeBit ρ C w) (few : e + 1 + card I ≤ 2 ^ k) :
    letI leg := ((Equiv.refl _).prodCongr ε).trans (nodeBitEquivWireDart δ)
    ∃ name : _ ⊕ _ × I ↪ _, ∀ j d,
      (glue leg name 0 d).map (PeriodicEdge.translate j) id = glue leg name j d := by
  have legs : e + 1 = ρ + card C * w * 2 := by simpa using Fintype.card_congr ε
  obtain ⟨number⟩ : Nonempty (C × Fin w ⊕ I ↪ Node k) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨name, name_wire, name_inner⟩ :
      ∃ name : Node k × C × Fin w ⊕ Node k × I ↪ Node k × Node k,
        (∀ j wire, name (.inl (j, wire)) = (j, number (.inl wire))) ∧
        ∀ j a, name (.inr (j, a)) = (j, number (.inr a)) :=
    ⟨(Equiv.prodSumDistrib ..).symm.toEmbedding.trans (.prodMap (.refl _) number),
      fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨name, ?_⟩
  rintro j ⟨i | a, b⟩
  · rcases input : ε i with l | ⟨⟨c, l⟩, received⟩
    ·
      simp [glue, graft, nodeBitEquivWireDart, input]
    ·
      simp [glue, graft, nodeBitEquivWireDart, input, name_wire, add_comm]
  ·
    simp [glue, graft, name_inner]

theorem exists_periodicVertexModel {n c : ℕ} {T : Type} [Fintype T] (few : card T ≤ 2 ^ n)
    (row : T → TileRow k ρ n c) : ∃ (𝒬 : PeriodicVertexModel k ρ n c) (index : 𝒬.Site → T),
      (fun s => (⟨s.val.1, index s⟩ : Σ _, T)).Bijective ∧ ∀ s, 𝒬.tile s.val.2 = row (index s) := by
  obtain ⟨key⟩ : Nonempty (T ↪ Node n) := Function.Embedding.nonempty_of_card_le (by simpa)
  let 𝒬 : PeriodicVertexModel k ρ n c := Function.extend key (some ∘ row) fun _ => none
  have written (u) : 𝒬 (key u) = row u := key.injective.extend_apply ..
  have numbered (s : 𝒬.Site) : ∃ u, key u = s.val.2 :=
    by_contra fun absent => by simpa [𝒬, Function.extend_apply' _ _ _ absent] using s.2
  choose index key_eq using numbered
  refine ⟨𝒬, index, ⟨fun s s' eq => ?_, fun ⟨j, u⟩ => ?_⟩, fun s => ?_⟩
  · exact Subtype.ext (Prod.ext congr($eq.1) (by simpa [key_eq] using congr(key $eq.2)))
  · exact ⟨⟨(j, key u), by simp [written]⟩, congrArg _ (key.injective (key_eq _))⟩
  · simp [PeriodicVertexModel.tile, ← key_eq, written]

open Classical VertexModel in
theorem DiscModel.exists_isSurface {t c v : ℕ} (𝒟 : DiscModel e t c) {cap : Exponent c}
    (sites : cap 1 = (2 ^ k * v : ℕ)) (ht : t ^ 4 ≤ k) {ε : Fin (e + 1) ≃ NodeBit ρ C w}
    (first : ∃ i, ε 0 = .inl i) (genus : GenusLE
      (fun j => .ofFn fun i => legOrInnerEdgeWireDart (nodeBitEquivWireDart δ (j, ε i))) (2 ^ k * (ρ + 1))) :
    ∃ 𝒬 : PeriodicVertexModel k ρ (t ^ 4) c, 𝒬.IsSurface cap v ∧ ∀ x : Node k → Bits ρ,
      𝒬.valueModOne cap x.uncurry = ∑ y, read cap (∏ j, 𝒟.value (nodeInput δ x y j ∘ ε)) := by
  let leg := ((Equiv.refl _).prodCongr ε).trans (nodeBitEquivWireDart δ)
  obtain ⟨i, first⟩ := first
  have input (j) : ∃ l, leg (j, 0) = .inl l := by simp [leg, nodeBitEquivWireDart, first]
  have short : t ≤ k := (Nat.le_self_pow four_ne_zero t).trans ht
  obtain ⟨name, moved : ∀ j d,
      (glue leg name 0 d).map (PeriodicEdge.translate j) id = glue leg name j d⟩ :=
    exists_translate_glue_eq δ ε (by grw [𝒟.card_edge, short])
  let 𝒮 := glued leg name constantString 𝒟.vertexModel
  have maps : FormsMaps 𝒮.darts (2 ^ k * (ρ + 1)) := by
    rw [darts_glued]
    exact formsMaps_gluedList input 𝒟.formsDiscs _ _ genus
  let row (u) : TileRow k ρ (t ^ 4) c :=
    (⟨𝒮.lettersAt ⟨0, u⟩, 𝒮.lettersAt_ne_nil _, by simp [𝒮, 𝒟.length_le]⟩, (𝒟.exponent u).code k)
  obtain ⟨𝒬, tile, ⟨apart, onto⟩, tile_eq⟩ := exists_periodicVertexModel
    (by grw [Fintype.card_subtype_le, 𝒟.card_site, Nat.div_le_self]) row
  let π (s : 𝒬.Site) : 𝒮.Site := ⟨s.val.1, tile s⟩
  have letters_eq (s) : 𝒬.vertexModel.lettersAt s = 𝒮.lettersAt (π s) := by
    simp [tile_eq, row, 𝒮, π, leg, moved, ShortList.map]
  have darts_eq : 𝒬.vertexModel.darts = 𝒮.darts ∘ π := funext fun s => congrArg _ (letters_eq s)
  have read_eq (K) : 𝒬.weight cap K = read cap (∏ s ∈ K, 𝒟.table (tile s)) := by
    have few : #K ≤ 2 ^ (2 * k) := by
      grw [card_le_univ, Fintype.card_subtype_le, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, ht, two_mul, pow_add]
    simp only [PeriodicVertexModel.weight, tile_eq]
    exact (read_prod_eq few fun s i => by grw [𝒟.abs_le, short]).symm
  have surface : 𝒬.IsSurface cap v :=
    { formsMaps := darts_eq ▸ fun V _ u => maps V (π ∘ u)
      capped K many := by
        rw [read_eq, prod_term, read_dyadic, propIndicator_of_neg, zero_smul]
        exact fun within => many.not_ge <| Int.ofNat_le.1 <|
          (𝒟.card_le_sum_exponent K (tile ·)).trans ((within.2 1).trans sites.le) }
  refine ⟨𝒬, surface, fun x => ?_⟩
  have data_eq (y j) : nodeData leg x.uncurry y j = nodeInput δ x y j ∘ ε := by
    funext i
    cases h : ε i <;> simp [nodeData, leg, nodeInput, nodeBitEquivWireDart, h]
  let legs := legLetters (A := Node k × Node k) (constantString (n := t ^ 4) ∘ x.uncurry)
  have value_eq :=
    calc 𝒬.vertexModel.partitionFunction (𝒟.table <| tile ·) legs
      _ = 𝒮.partitionFunction (𝒟.table ·.2) legs := by
          nth_rw 1 [← Multiset.map_id legs]
          exact partitionFunction_map Function.injective_id (fun _ => rfl) apart
            (by simpa only [List.map_id]) (entries := fun _ => rfl)
            (zero := by simp [onto.range_eq])
      _ = ∑ y, ∏ j, 𝒟.value (nodeInput δ x y j ∘ ε) := by
          simp only [← data_eq]
          convert partitionFunction_glued input 𝒟.formsDiscs maps 𝒟.table
  simpa only [PeriodicVertexModel.valueModOne, read_eq, partitionFunction, map_sum] using!
    congrArg (read cap) value_eq

open Classical in
theorem exists_discModel_eq_sum {I T : Type} [Fintype I] [HasCode T] [Fintype T] {h s t : ℕ}
    {scale : GrowthScale} (ε : Fin (e + 1) ≃ I) {p : (I → Bool) × T → Prop} {a : T → Fin h}
    (hp : HasCircuitOfLevel (t ^ 4) scale s p)
    (ha : ∀ i, HasCircuitOfLevel (t ^ 4) scale s (a · = i)) (few : card I ≤ scale s)
    (short : size T ≤ scale s) (ht : 8 ≤ t) (hm : scale (s + 10) ∈ Set.Icc h (2 ^ t)) :
    ∃ 𝒟 : DiscModel e (16 * t) 1,
      ∀ u, 𝒟.value (u ∘ ε) = ∑ r with p (u, r), term ![a r, scale (s + 10)] := by
  set m := scale (s + 10)
  obtain ⟨h_le, m_le⟩ := hm
  have legs : e + 1 ≤ scale s := by simpa [← Fintype.card_congr ε] using few
  have grids (i) : ∃ G : List (Bits (t ^ 4 + 8)) → ℤ, IsPlanarCount m (e + 1) G ∧
      ∀ u, G (.ofFn (constantString ∘ u ∘ ε)) = ∑ r, propIndicator (p (u, r) ∧ a r = i) := by
    have decides := (hp.mono s.le_succ).and ((ha i).comp (.snd .id))
    obtain ⟨A, _, _, r, small, count⟩ := decides.exists_solutionCount_eq
    obtain ⟨G, grid, G_eq⟩ := exists_isPlanarCount_solutionCount e.succ_pos ε r
    exact ⟨G, grid.mono (by grw [small, sq]; level), fun u => (G_eq _).trans (count u)⟩
  choose G fills value using grids
  let F (i : Fin h) (l) := G i l • term ![i, m]
  have network (i) : IsPlanarContraction (smallTerms (2 ^ (16 * t))) m (e + 1) (F i) :=
    have sites : m ≤ 2 ^ (16 * t) := by log_bound
    have power : i.1 ≤ 2 ^ (16 * t) := by omega
    (fills i).isPlanarContraction_term le_rfl (by simpa using mod_cast And.intro power sites)
  have wide : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  have data : card (Bits (t ^ 4 + 8)) ≤ 2 ^ (3 * t ^ 4) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    log_bound
  have edges : e + 1 ≤ 2 ^ t := m_le.trans' (by level)
  have terms : h ≤ 2 ^ (105 * t ^ 4) := (h_le.trans m_le).trans (by log_bound)
  obtain ⟨𝒟, value_eq⟩ := (formsDiscs_legDarts (e := e)).exists_discModel ht data
    (ne := by simp [legDarts]) (T := fun _ => Fin h) (F := (F ·.2))
    (fun c => by simpa [legDarts] using network c.2) m_le (by simpa using edges)
    (by simpa using terms) constantString
  refine ⟨𝒟, fun u => ?_⟩
  calc _ = ∑ i, F i (.ofFn (constantString ∘ u ∘ ε)) :=
        (value_eq _).trans (partitionFunction_legDarts (∑ i, F i ·) _)
    _ = ∑ r, ∑ i : Fin h, (propIndicator (p (u, r) ∧ a r = i) : ℤ) • term ![i, m] := by
        simp only [F, value, sum_smul]
        exact sum_comm
    _ = _ := by simp [propIndicator_eq_ite, sum_filter, ite_and]

open Classical in
theorem exists_eq_sum_valueModOne {t₀ V : ℕ} {scale : GrowthScale} {A : Type} [HasCode A]
    {Φ : (Node k → A) → UnitAddCircle} (hΦ : IsLocalValue (t₀ ^ 4) scale w Φ)
    (hρ : scale 40 = ρ) (hw : w ≤ scale 70) (ht : 8 ≤ t₀) (top : scale 1100 ≤ 2 ^ t₀)
    (hV : 2 ^ k * scale 1100 ≤ V) (short : k ≤ scale 40 ∧ size A ≤ scale 40)
    {pad : Node k × A → Bits ρ} (spells : pad.Injective)
    (easy : HasCircuitOfLevel (t₀ ^ 4) scale 1000 pad) :
    ∃ (C : Type) (_ : Fintype C) (δ : C → Node k), card C ≤ ρ ∧
      ∀ {e} (ε : Fin (e + 1) ≃ NodeBit ρ C w), ∃ 𝒟 : DiscModel e (16 * t₀) 1, ∀ α,
        Φ α = ∑ y, 𝒟.valueModOne ![] V (nodeInput δ (fun j => pad (j, α j)) y · ∘ ε) := by
  obtain ⟨Ω, _, _, T, a, coded, decided, shares, Φ_eq⟩ := hΦ
  obtain ⟨W, C, _, _, δ, send, test, fits, few, sends, tests, rfl⟩ := decided
  obtain ⟨k_le, A_le⟩ := short
  obtain ⟨word, writes, written⟩ := exists_padding (α := W) (J := Fin w) (by simpa)
  have ⟨ρ_le, W_le, C_le⟩ : ρ ≤ scale 40 ∧ size W ≤ scale 70 ∧ card C ≤ scale 40 :=
    ⟨by omega, by omega, by level⟩
  refine ⟨C, inferInstance, δ, by omega, fun {e} ε => ?_⟩
  let State := Node k × (A × Ω) × (C → W)
  have := Fintype.ofFinite State
  let shown : State → NodeBit ρ C w → Bool := fun (j, (x, ω), got) =>
    Sum.elim (pad (j, x)) fun ((c, l), b) => word (if b then got c else send (j, x, ω)) l
  let guess : State → Ω := fun (_, (_, ω), _) => ω
  have decides : HasCircuitOfLevel (t₀ ^ 4) scale 1090 fun (u, t) => shown t = u ∧ test t := by
    simp only [shown, State, funext_iff, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr]
    first_order [easy, sends, written (t₀ ^ 4) scale 0, tests]
  have exponent (i) : HasCircuitOfLevel (t₀ ^ 4) scale 1090 fun t => a (t.1, guess t) = i :=
    ((shares i).mono (by omega)).comp (by first_order)
  let weight (t : State) := term ![a (t.1, guess t), scale 1100]
  obtain ⟨𝒟, value_eq⟩ : ∃ 𝒟 : DiscModel e (16 * t₀) 1,
      ∀ u, 𝒟.value (u ∘ ε) = ∑ t with shown t = u ∧ test t, weight t := by
    convert exists_discModel_eq_sum ε decides exponent (by level) (by unfold State; level) ht
      ⟨by level, top⟩
  refine ⟨𝒟, fun α => ?_⟩
  let seen := nodeInput (w := w) δ fun j => pad (j, α j)
  let words (ω : Node k → Ω) : Node k × C × Fin w → Bool := fun (j, _, l) =>
    word (send (j, α j, ω j)) l
  let state (ω : Node k → Ω) (j) : State :=
    (j, (α j, ω j), fun c => send (j + δ c, α (j + δ c), ω (j + δ c)))
  have shows_iff (y t) : (∀ j, shown (t j) = seen y j) ↔ ∃ ω, words ω = y ∧ state ω = t := by
    constructor
    case mpr =>
      rintro ⟨ω, rfl, rfl⟩
      simp [shown, seen, nodeInput, words, state, funext_iff]
    intro shows
    obtain ⟨ω, got, rfl⟩ : ∃ (ω : Node k → Ω) (got : Node k → C → W),
        t = fun j => (j, (α j, ω j), got j) := by
      refine ⟨guess ∘ t, fun j => (t j).2.2, funext fun j => ?_⟩
      simpa [State, guess, Prod.ext_iff] using spells congr($(shows j) ∘ .inl)
    obtain rfl : words ω = y := funext fun (j, c, l) => by
      simpa [shown, seen, nodeInput] using congr($(shows j) (.inr ((c, l), false)))
    have received (j c) : word (got j c) = word (send (j + δ c, α (j + δ c), ω (j + δ c))) :=
      funext fun l => congr($(shows j) (.inr ((c, l), true)))
    exact ⟨ω, rfl, by simp only [state, ← writes (received _ _)]⟩
  have kept (ω) : read ![((16 * t₀) ^ 4 * V : ℕ), V] (∏ j, weight (state ω j)) =
      (∏ j, ((-2) ^ (a (j, ω j)).1)⁻¹ : ℝ) :=
    read_prod_term (fun j => (Fin.is_le _).trans (by level)) (by positivity) (by simpa)
  suffices ∑ ω with ∀ j, test (state ω j), ∏ j, weight (state ω j) =
      ∑ y, ∏ j, ∑ t with shown t = seen y j ∧ test t, weight t by
    simp only [DiscModel.valueModOne, value_eq, ← map_sum, ← this, seen]
    simpa only [map_sum, kept, QuotientAddGroup.mk_sum] using! Φ_eq α
  simp only [prod_univ_sum, sum_sigma']
  refine sum_bij (fun ω _ => ⟨words ω, state ω⟩) ?mem ?injective ?onto fun _ _ => rfl <;>
    simp only [mem_sigma, Fintype.mem_piFinset, mem_filter_univ,
      forall_and (α := Node k), shows_iff]
  case mem => exact fun ω passes => ⟨mem_univ _, ⟨ω, rfl, rfl⟩, passes⟩
  case injective => exact fun _ _ _ _ eq => congr(guess ∘ $eq.2)
  case onto =>
    rintro ⟨_, _⟩ ⟨-, ⟨ω, rfl, rfl⟩, passes⟩
    exact ⟨ω, passes, rfl⟩

theorem exists_isSurface_of_isLocalValue {t₀ t : ℕ} {scale : GrowthScale}
    (shrinks : ReducesVertices (scale 1100) (16 * t₀) t) (ht : 8 ≤ t₀)
    (top : scale 1100 ≤ 2 ^ t₀) (hk : k ∈ Set.Icc (t ^ 4) (scale 40)) (hρ : scale 40 = ρ)
    (hw : w ∈ Set.Icc ρ (scale 65)) :
    ∃ c ≤ t, ∃ cap : Exponent c, cap 0 ≤ (2 ^ k * scale 70 : ℕ) ∧
      ∀ {A : Type} [HasCode A] {pad : Node k × A → Bits ρ} {Φ},
      size A ≤ scale 40 → pad.Injective → HasCircuitOfLevel (t₀ ^ 4) scale 1000 pad →
      IsLocalValue (t₀ ^ 4) scale w Φ →
      ∃ 𝒬 : PeriodicVertexModel k ρ (t ^ 4) c, 𝒬.IsSurface cap (13 * ρ * w) ∧
        ∀ α, ‖𝒬.valueModOne cap (fun p => pad (p.1, α p.1) p.2) - Φ α‖ ≤ 1 / 8 := by
  classical
  obtain ⟨wide, w_le⟩ := hw
  have ρ_pos : 0 < ρ := hρ ▸ scale.one_le 40
  let V := 2 ^ k * (13 * ρ * w)
  obtain ⟨c, hc, cap, discs⟩ := shrinks V
  have halves : t ^ 4 * (13 * ρ * w) ≤ scale 70 := by
    grw [hk.1, hk.2, ← hρ]
    level
  let cap' : Exponent (c + 1) := vecCons (t ^ 4 * V : ℕ) (vecCons V cap)
  refine ⟨c + 1, hc, cap', Int.ofNat_le.2 (by grw [← halves, mul_left_comm]),
    fun {A _ pad Φ} fits spells easy hΦ => ?_⟩
  have enough : 2 ^ k * scale 1100 ≤ scale 1100 * V :=
    (mul_comm ..).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by nlinarith)))
  obtain ⟨C, _, δ, few : card C ≤ ρ, grids⟩ :=
    exists_eq_sum_valueModOne hΦ hρ (by level) ht top enough ⟨hk.2, fits⟩ spells easy
  obtain ⟨e, ε, first, segmentFamilies⟩ := exists_segmentFamilies (w := w) δ ρ_pos (few.trans ρ.le_succ)
  obtain ⟨𝒟₀, Φ_eq⟩ := grids ε
  have e_eq : e + 1 = ρ + card C * w * 2 := by simpa using Fintype.card_congr ε
  have legs : 4 * (e + 1) < 13 * ρ * w := by nlinarith
  obtain ⟨𝒟, near⟩ : ∃ 𝒟 : DiscModel e t (c + 1), ∀ x : Node k → Bits (e + 1),
      ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (scale 1100 * V) x‖ ≤
        2 * (2 ^ 2 ^ k / 2 ^ V) := by
    simpa using discs (Node k) 𝒟₀ (by simpa [V, mul_left_comm 4])
  obtain ⟨𝒬, surface, value_eq⟩ := 𝒟.exists_isSurface (cap := cap') rfl hk.1 first segmentFamilies
  refine ⟨𝒬, surface, fun α => ?_⟩
  let x (y) (j) := nodeInput δ (fun j => pad (j, α j)) y j ∘ ε
  have 𝒬_sum : 𝒬.valueModOne cap' (fun p => pad (p.1, α p.1) p.2) =
      ∑ y, 𝒟.valueModOne cap V (x y) := value_eq fun j => pad (j, α j)
  have Φ_sum : Φ α = ∑ y, 𝒟₀.valueModOne ![] (scale 1100 * V) (x y) := Φ_eq α
  let u := 2 ^ k * (card C * w)
  have wires : u + 2 ^ k + 4 ≤ V :=
    calc _ ≤ 2 ^ k * (card C * w + 5) := by grind [k.two_pow_pos]
      _ ≤ V := Nat.mul_le_mul_left _ (by omega)
  rw [𝒬_sum, Φ_sum, ← sum_sub_distrib]
  calc _ ≤ 2 ^ u * (2 * (2 ^ 2 ^ k / 2 ^ V) : ℝ) := by
        grw [norm_sum_le, near]
        simp [u]
    _ ≤ 2 ^ u * (2 * (2 ^ 2 ^ k / 2 ^ (u + 2 ^ k + 4))) := by gcongr; exact one_le_two
    _ = 1 / 8 := by field

end PlaneNet
