import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.Patches
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Diagonalization.SortedListing
later_mathlib

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A Δ E α : Type} {g k ρ n c a v ℓ : ℕ} {σ : GrowthScale}

namespace KeyedVertexModel
variable {S T : Type} (key : T → S) (shown : S → Multiset (Dart E × Δ))
  (outer : Node k × α → Multiset (Dart E × Δ)) (exponent : S → TermCode k c)

def spread : KeyedVertexModel k c α S (Option (Dart E × Δ)) E Δ where
  IsSite u := u.1 ∈ Set.range key ∧ u.2 ∈ {none} + (shown u.1).map some
  needs s := {none} + (shown s).map some
  letters u := items fun _ : Fin 1 => u.2
  outer := outer
  exponent u := u.2.elim (exponent u.1) fun _ => 0

variable {key shown} in
theorem exists_bijOn_spread [Fintype T] (apart : key.Injective)
    (nodup : ∀ t, (shown (key t)).Nodup) (x) :
    let 𝓘 := spread key shown outer exponent
    ∃ sites, Set.BijOn sites
      {L : Finset T | excess flipLetter (L.1.bind (shown <| key ·) + ∑ j, outer (j, x j)) = 0}
      {M | 𝓘.IsConfiguration x M} ∧ ∀ L, ∑ u ∈ sites L, 𝓘.exponent u = ∑ t ∈ L, exponent (key t) ∧
        #(sites L) = ∑ t ∈ L, (1 + (shown (key t)).card) := by
  intro 𝓘
  let sites (L : Finset T) := (L.sigma fun t => insertNone ⟨_, nodup t⟩).map
    ((Equiv.sigmaEquivProd ..).toEmbedding.trans (.prodMap ⟨key, apart⟩ (.refl _)))
  have total {R : Type} [AddCommMonoid R] (L) (f : _ → R) : ∑ u ∈ sites L, f u =
      ∑ t ∈ L, (f (key t, none) + ((shown (key t)).map fun e => f (key t, some e)).sum) := by
    simp [sites, sum_sigma]
  have letters (L) : (sites L).1.bind 𝓘.letters = L.1.bind (shown <| key ·) :=
    (total L _).trans (sum_congr rfl (by simp [𝓘, spread, items_eq_sum_singleton]))
  have mem (L s i) : (s, i) ∈ sites L ↔ (∃ t ∈ L, key t = s) ∧ i ∈ 𝓘.needs s := by
    rw [mem_map]
    constructor
    · rintro ⟨⟨t, i⟩, member, ⟨⟩⟩
      exact (mem_sigma.1 member).imp_left (⟨t, ·, rfl⟩)
    · rintro ⟨⟨t, ht, rfl⟩, hi⟩
      exact ⟨⟨t, i⟩, mem_sigma.2 ⟨ht, hi⟩, rfl⟩
  have valid (s i) : 𝓘.IsSite (s, i) ↔ (∃ t, key t = s) ∧ i ∈ 𝓘.needs s := .rfl
  have head (s) : none ∈ 𝓘.needs s := by simp [𝓘, spread]
  refine ⟨sites, ⟨fun L paired => ?maps, fun L _ L' _ eq => ?injective, fun M hM => ?onto⟩,
    fun L => ⟨by simp [total, 𝓘, spread], by simpa using total (R := ℕ) L 1⟩⟩
  case maps => exact { valid := by grind, closed := by grind, paired := by rwa [letters] }
  case injective =>
    ext t
    simpa [mem, apart.eq_iff, head] using congr((key t, none) ∈ $eq)
  case onto =>
    let L := univ.filter fun t => (key t, none) ∈ M
    have eq : sites L = M := by
      ext ⟨s, i⟩
      simp only [mem, L, mem_filter_univ]
      grind [hM.valid (s, i), hM.closed (s, i), hM.closed (s, none)]
    exact ⟨L, by simpa only [← eq, letters] using! hM.paired, eq⟩

end KeyedVertexModel

variable (Λ A Δ g) in
abbrev FilledVertex := VertexLabel Λ A g × ShortList (Dart (Λ ⊕ A) × Δ × EndLabels Λ A g)

def FilledVertex.vertex (u : FilledVertex Λ A Δ g) : LabelledVertex Λ A g :=
  u.map id (.map (.map id Prod.snd))

section
variable (m : Multiset (FilledVertex Λ A Δ g))

def lettersOf := m.bind (Multiset.ofList ·.2.val)

noncomputable def portsOf := (lettersOf m).filter (flipLetter · ∉ lettersOf m)

@[mk_iff] structure IsFilledPatch [LinearOrder (Dart (Λ ⊕ A))] : Prop where
  isPatch : IsPatch (m.map (·.vertex))
  nodup : (lettersOf m).Nodup
  pos : 0 < (portsOf m).card

end

namespace VertexModel
open LabelledSite
variable [Fintype Λ] [Fintype A] [Fintype Δ] {γ : ℕ} {𝒮 : VertexModel (Λ ⊕ A) Δ} {x : Λ → Δ}

section
variable (P : Finset (𝒮.clusterLabelled g).Site)

abbrev filledVertices : Multiset (FilledVertex Λ A Δ g) := P.1.map fun u => (u.siteLabel, u.letters)

theorem lettersOf_filledVertices :
    lettersOf (filledVertices P) = P.1.bind (Multiset.ofList ·.letters.1) := Multiset.bind_map ..

end

variable [LinearOrder (Dart (Λ ⊕ A))]

variable (𝒮 g) in
abbrev FilledPatch := {P : Finset (𝒮.clusterLabelled g).Site // IsFilledPatch (filledVertices P)}

theorem FilledPatch.card_le (P : 𝒮.FilledPatch g) : #P.1 ≤ massBound g := by
  grind [P.2.isPatch.card_le, Multiset.card_map, card_def]

theorem mem_range_filledPatch [Nonempty Λ] (maps : FormsMaps 𝒮.darts γ) (J)
    (hJ : J ∈ configurations _ (labelledLegs x)) (F) (sub : F ⊆ J) (P) (patch : IsConnectedPatch P)
    (eq : F.1.map vertex = P.1) : F ∈ Set.range (Subtype.val : 𝒮.FilledPatch g → _) := by
  let m := filledVertices F
  have paired := mem_configurations.1 hJ
  have vertices : m.map (·.vertex) = P.1 := (Multiset.map_map ..).trans eq
  have nodup : (lettersOf m).Nodup := lettersOf_filledVertices F ▸
    Multiset.nodup_of_le (sum_le_sum_of_subset sub) (maps.labelled.nodup_map_fst paired).of_map
  have pos : portsOf m ≠ 0 := by
    intro portless
    have same : excess flipLetter (lettersOf m) = excess flipLetter (portsOf m) :=
      (excess_filter flipLetter_flipLetter nodup).symm
    have closed : (𝒮.clusterLabelled g).PairsUp 0 F.1 := by
      rwa [portless, lettersOf_filledVertices] at same
    have apart : Disjoint F J := disjoint_val.1 (maps.labelled.disjoint paired closed)
    have empty : P = ∅ := by simpa [apart.eq_bot_of_le sub] using eq.symm
    simpa [empty] using patch.nonempty
  exact ⟨⟨_, vertices ▸ patch.toIsPatch, nodup, Multiset.card_pos.2 pos⟩, rfl⟩

end VertexModel

abbrev CodedSite (k ρ n g : ℕ) :=
  (Node k × Node n) × FilledVertex (Node k × Fin ρ) (Node k × Node k) (Bits (n + 1)) g

namespace PeriodicVertexModel
open VertexModel
variable [HasCode (Fin ρ)] (𝒬 : PeriodicVertexModel k ρ n c)

noncomputable local instance : LinearOrder (Dart (PeriodicEdge k ρ)) := codeOrder _

noncomputable local instance : LinearOrder (CodedSite k ρ n g) := codeOrder _

variable (g) in
def encode : (𝒬.vertexModel.clusterLabelled g).Site ↪ CodedSite k ρ n g :=
  ⟨fun u => (u.site.val, u.siteLabel, u.letters), fun _ _ eq =>
    LabelledSite.ext (Subtype.ext congr($eq.1)) congr($eq.2.1) congr($eq.2.2)⟩

omit [HasCode (Fin ρ)] in
theorem mem_range_encode {u : CodedSite k ρ n g} : u ∈ Set.range (𝒬.encode g) ↔ (𝒬 u.1.2).isSome ∧
    (𝒬.tile u.1.2).lettersAt u.1.1 = u.2.2.map (Prod.map id Prod.fst) ∧ u.2.vertex.IsWellLabelled :=
  ⟨fun ⟨v, eq⟩ => eq ▸ ⟨v.site.2, Subtype.ext v.lettersAt_eq, v.valid⟩,
    fun ⟨used, shows, valid⟩ => ⟨⟨⟨u.1, used⟩, _, _, congrArg Subtype.val shows, valid⟩, rfl⟩⟩

variable {𝒬} in
noncomputable def patchTable (P : 𝒬.vertexModel.FilledPatch g) :=
  places (massBound g) ((P.1.map (𝒬.encode g)).sort (codeOrder _).le)

theorem items_patchTable_eq_map_encode (P : 𝒬.vertexModel.FilledPatch g) :
    items (patchTable P) = P.val.1.map (𝒬.encode g) :=
  (items_places (by simpa using P.card_le)).trans (sort_eq ..)

theorem mem_range_patchTable {F} : F ∈ Set.range (patchTable (g := g) (𝒬 := 𝒬)) ↔
    (∀ p q, p < q → IsBefore (F p) (F q)) ∧ (∀ u ∈ items F, u ∈ Set.range (𝒬.encode g)) ∧
      IsFilledPatch ((items F).map (·.2)) := by
  rw [forall_isBefore_iff]
  constructor
  · rintro ⟨P, rfl⟩
    rw [items_patchTable_eq_map_encode, Multiset.map_map]
    exact ⟨⟨_, by simpa using P.card_le, rfl⟩, by simp, P.2⟩
  · rintro ⟨⟨M, few, rfl⟩, known, patch⟩
    rw [items_places (by simpa), sort_eq] at known patch
    have coded : M ⊆ univ.map (𝒬.encode g) := fun u hu => by simpa using known u hu
    obtain ⟨P, -, rfl⟩ := subset_map_iff.1 coded
    exact ⟨⟨P, by rwa [map_val, Multiset.map_map] at patch⟩, rfl⟩

variable (g) (pad : Node k × α → Bits ρ)

noncomputable abbrev keyedPatchModel :=
  KeyedVertexModel.spread (patchTable (g := g) (𝒬 := 𝒬)) (fun F => portsOf ((items F).map (·.2)))
    (outer := fun y => items fun i =>
      some ((.inl (y.1, i), true), fun _ => pad y i, Classical.arbitrary _))
    (exponent := fun F => ((items F).map fun u => (𝒬.tile u.1.2).2).sum)

theorem exists_bijOn_keyedPatchModel [NeZero ρ] {γ : ℕ} (maps : FormsMaps 𝒬.vertexModel.darts γ)
    (x : Node k → α) :
    let 𝓘 := 𝒬.keyedPatchModel g pad
    let 𝒦 := 𝒬.vertexModel.configurations
      (legLetters (constantString ∘ fun p => pad (p.1, x p.1) p.2))
    ∃ lift, Set.BijOn lift 𝒦 {M | 𝓘.IsConfiguration x M} ∧ ∀ K ∈ 𝒦,
      ∑ u ∈ lift K, 𝓘.exponent u = ∑ s ∈ K, (𝒬.tile s.val.2).2 ∧
      2 ^ g * #(lift K) ≤ 2 * (8 * #K + 2 ^ g * (2 ^ k * ρ) + γ * massBound g) := by
  intro 𝓘 𝒦
  let Patch := 𝒬.vertexModel.FilledPatch g
  let ports (P : Patch) := portsOf (filledVertices P.1)
  let bits : _ → Bits (n + 1) := constantString ∘ fun p : Node k × Fin ρ => pad (p.1, x p.1) p.2
  have ne (P : Patch) : P.1.Nonempty := nonempty_iff_ne_empty.2 fun empty => by
    simpa [empty, portsOf, lettersOf_filledVertices] using P.2.pos
  have passes (P : Patch) : IsPatch (P.val.1.map LabelledSite.vertex) := by
    simpa only [Multiset.map_map] using! P.2.isPatch
  let paired := {L : Finset Patch |
    excess flipLetter (L.1.bind ports) = excess flipLetter (labelledLegs bits)}
  obtain ⟨patches, divides, few⟩ : ∃ patches, Set.BijOn patches 𝒦 paired ∧ ∀ K ∈ 𝒦,
      (patches K).1.bind (·.val.1.map LabelledSite.site) = K.1 ∧
      2 ^ g * ∑ P ∈ patches K, (ports P).card ≤
        8 * #K + 2 ^ g * card (Node k × Fin ρ) + γ * massBound g :=
    exists_bijOn_patches maps (fun _ => ShortList.length_le _) bits Subtype.val_injective ne passes
      (ports := fun P => by simpa [ports, portsOf, lettersOf_filledVertices] using P.2.nodup)
      (onto := mem_range_filledPatch maps)
  have apart : (patchTable : Patch → _).Injective := fun P P' eq => by
    simpa [items_patchTable_eq_map_encode, Multiset.map_eq_map (𝒬.encode g).injective, Subtype.ext_iff]
      using congrArg items eq
  have vertices (P : Patch) : (items (patchTable P)).map (·.2) = filledVertices P.1 := by
    rw [items_patchTable_eq_map_encode, Multiset.map_map]
    rfl
  have legs : ∑ j, 𝓘.outer (j, x j) = (labelledLegs bits).map flipLetter := by
    simp only [𝓘, KeyedVertexModel.spread, items_eq_sum_singleton, ← Fintype.sum_prod_type', dartLabelMultiset,
      Multiset.map_map]
    exact Multiset.bind_singleton ..
  let exponent (P : Patch) := ((items (patchTable P)).map fun u => (𝒬.tile u.1.2).2).sum
  obtain ⟨sites, spreads, keeps⟩ : ∃ sites, Set.BijOn sites paired {M | 𝓘.IsConfiguration x M} ∧
      ∀ L, ∑ u ∈ sites L, 𝓘.exponent u = ∑ P ∈ L, exponent P ∧
        #(sites L) = ∑ P ∈ L, (1 + (ports P).card) := by
    simpa only [vertices, legs, map_add, excess_map_self flipLetter_flipLetter, add_neg_eq_zero]
      using! KeyedVertexModel.exists_bijOn_spread 𝓘.outer
      (fun F => ((items F).map fun u => (𝒬.tile u.1.2).2).sum) apart
      (shown := fun F => portsOf ((items F).map (·.2)))
      (nodup := by simpa only [vertices, portsOf] using (·.2.nodup.filter _)) x
  refine ⟨sites ∘ patches, spreads.comp divides, fun K hK => ⟨(keeps _).1.trans ?sums, ?few⟩⟩
  case sums =>
    show ∑ P ∈ patches K, exponent P = ∑ s ∈ K, (𝒬.tile s.val.2).2
    rw [sum_eq_multiset_sum K, ← (few K hK).1]
    simp [exponent, items_patchTable_eq_map_encode, Multiset.map_bind, Multiset.sum_bind]
    rfl
  have twice (P) : 1 + (ports P).card ≤ 2 * (ports P).card := by grind [P.2.pos]
  calc 2 ^ g * #(sites (patches K))
    _ ≤ 2 * (2 ^ g * ∑ P ∈ patches K, (ports P).card) := by
        grw [(keeps _).2, twice, ← mul_sum, mul_left_comm]
    _ ≤ _ := by simpa using (few K hK).2

end PeriodicVertexModel

section
variable {γ : Type} [HasCode Λ] [HasCode A] [HasCode Δ] [HasCode E] [HasCode γ] {t : ℕ}

@[fun_prop] theorem hasCircuitOfLevel_obeysClusterRules {N U : Type} [HasCode N] [HasCode U]
    [LinearOrder N] {G s : ℕ} {μ : γ → Multiset U}
    {lab : U → ClusterLabel N s} {far Q Q'} (hμ : IsListed ℓ σ t Q μ)
    (own : HasCircuitOfLevel ℓ σ t lab) (other : IsListed ℓ σ t Q' far)
    (less : HasCircuitOfLevel ℓ σ t fun z : N × N => z.1 < z.2) (hN : size N ≤ σ t)
    (hs : s ≤ σ t) (hG : G ≤ σ t) :
    HasCircuitOfLevel ℓ σ (t + 600) fun x => ObeysClusterRules G lab far (μ x) := by
  have short := other.1
  simp only [obeysClusterRules_iff, isNextName_iff, MergeCondition, Precedes, ← Multiset.card_map lab,
    ← Multiset.card_nsmul, ← Multiset.card_add, and_imp, forall_exists_index,
    forall_apply_eq_imp_iff₂, ← not_le (α := ℕ)]
  first_order [hμ, own, other, less]

theorem apply_eq_ite {X : Type} (c : Bool → X) (b) : c b = if b then c true else c false := by
  cases b <;> rfl

variable (hΛ : size Λ ≤ σ 22) (hA : size A ≤ σ 22) (hΔ : size Δ ≤ σ 22)
    (label : size (VertexLabel Λ A g) ≤ σ 29)
  {m : γ → Multiset (FilledVertex Λ A Δ g)} {Q : ℕ} (hm : IsListed ℓ σ t Q m)
include hΛ hA label

@[fun_prop] theorem hasCircuitOfLevel_isWellLabelled :
    HasCircuitOfLevel ℓ σ (t + 200) fun v : LabelledVertex Λ A g => v.IsWellLabelled := by
  simp only [LabelledVertex.isWellLabelled_iff, List.head?_eq_getElem?, List.getElem?_map,
    Option.mem_def, ← Multiset.mem_coe, ← Sum.isSome_getRight?_iff_isRight,
    apply_eq_ite _ (Prod.snd _)]
  first_order

@[fun_prop] theorem isListed_farLabels :
    IsListed ℓ σ (t + 200) 4 fun v : LabelledVertex Λ A g => v.farLabels := by
  simp only [LabelledVertex.farLabels, ← Sum.isSome_getRight?_iff_isRight,
    apply_eq_ite _ (Prod.snd _)]
  simp only [Dart.flip, Bool.not_eq_true', ← Bool.not_eq_true]
  first_order

@[fun_prop] theorem hasCircuitOfLevel_vertex :
    HasCircuitOfLevel ℓ σ (t + 100) (FilledVertex.vertex : FilledVertex Λ A Δ g → _) := by
  unfold FilledVertex.vertex
  first_order

include hΔ hm

@[fun_prop] theorem isListed_lettersOf :
    IsListed ℓ σ (t + 60) (Q * 4) fun x => lettersOf (m x) := by
  unfold lettersOf
  first_order [hm]

@[fun_prop] theorem isListed_portsOf : IsListed ℓ σ (t + 150) (Q * 4) fun x => portsOf (m x) := by
  unfold portsOf
  first_order [hm]

end

theorem PeriodicVertexModel.isEasy_keyedPatchModel [HasCode (Fin ρ)] [HasCode α]
    (𝒬 : PeriodicVertexModel k ρ n c)
    {cap : Exponent c} (sizes : HasEvaluatorSizes k ρ n a σ cap) (mass_le : massBound g ≤ a)
    {pad : Node k × α → Bits ρ} (spells : HasCircuitOfLevel n σ 50 pad) :
    (𝒬.keyedPatchModel g pad).IsEasy a n σ := by
  have row_le := sizes.size_tileRow_le
  obtain ⟨⟨hk, hn, hc⟩, rfl, leg, ⟨le_a, a_le⟩, -, nodes⟩ := sizes
  have rows : HasCircuitOfLevel n σ 20 (𝒬 ·) := .table _ (by simp)
  have lines : massBound g ≤ σ 60 := mass_le.trans a_le
  have gain : 2 ^ g ≤ σ 60 := lines.trans' (le_mul_of_le_of_one_le (by omega) (by bound))
  have pow_le : 2 ^ (192 * g) ≤ 2 ^ k :=
    calc 2 ^ (192 * g) ≤ 49 ^ (192 * g) := Nat.pow_le_pow_left (by decide) _
      _ ≤ massBound g := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ k := lines.trans (nodes.trans' (by level))
  have stages : 192 * g ≤ σ 0 := ((Nat.pow_le_pow_iff_right one_lt_two).1 pow_le).trans hk
  have dart : size (Dart (PeriodicEdge k (σ 40))) ≤ σ 26 := by level
  have site : size (CodedSite k (σ 40) n g) ≤ σ 36 := by level
  have nodup_iff {L : Type} (m : Multiset L) : m.Nodup ↔ ∀ e ∈ m, m.count e ≤ 1 := by
    grind [Multiset.nodup_iff_count_le_one, Multiset.count_eq_zero]
  let _ : LinearOrder (Dart (PeriodicEdge k (σ 40))) := codeOrder _
  let _ : LinearOrder (CodedSite k (σ 40) n g) := codeOrder _
  have sorted : HasCircuitOfLevel n σ 300
      fun (u, v) => IsBefore (T := CodedSite k (σ 40) n g) u v := by
    unfold IsBefore
    first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := n) site]
  have coded : HasCircuitOfLevel n σ 400 (· ∈ Set.range (𝒬.encode g)) := by
    simp only [𝒬.mem_range_encode (g := g), TileRow.lettersAt, tile]
    first_order [rows]
  have test : HasCircuitOfLevel n σ 850
      fun F : Fin (massBound g) → Option (CodedSite k (σ 40) n g) =>
        IsFilledPatch ((items F).map (·.2)) := by
    simp only [isFilledPatch_iff, isPatch_iff, nodup_iff, ← Nat.not_le, ← Multiset.card_nsmul,
      LabelledVertex.lastName]
    first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := n) dart]
  have tables : HasCircuitOfLevel n σ 880 (· ∈ Set.range (patchTable (g := g) (𝒬 := 𝒬))) := by
    simp only [mem_range_patchTable]
    first_order [sorted, coded, test]
  unfold keyedPatchModel KeyedVertexModel.spread
  exact
    { isSite := by first_order [tables]
      needs := ⟨_, by first_order⟩
      letters := ⟨card (Fin 1), by decide, by first_order⟩
      outer := ⟨card (Fin (σ 40)), by simp [le_a.le], by first_order [spells]⟩
      exponent := by first_order [rows]
      size_letter_le := by level
      size_site_le := by
        have port : size (Option (Dart (PeriodicEdge k (σ 40)) × Bits (n + 1) ×
            EndLabels (Node k × Fin (σ 40)) (Node k × Node k) g)) ≤ a * σ 38 :=
          le_mul_of_one_le_of_le le_a.pos (by level)
        grw [size_prod, size_pi, Fintype.card_fin, mass_le, port, ← mul_add]
        exact Nat.mul_le_mul_left a (by level) }

structure HasRoomToDivide (ρ g a v : ℕ) : Prop where
  le : massBound g ≤ a
  load : 2 * (8 * v + 2 ^ g * ρ + (ρ + 1) * massBound g) < 2 ^ g * a

theorem PeriodicVertexModel.isLocalValue [HasCode (Fin ρ)] {cap : Exponent c}
    (sizes : HasEvaluatorSizes k ρ n a σ cap)
    [HasCode α] {pad : Node k × α → Bits ρ} (spells : HasCircuitOfLevel n σ 50 pad)
    (division : HasRoomToDivide ρ g a v) {𝒬 : PeriodicVertexModel k ρ n c}
    (surface : 𝒬.IsSurface cap v) : IsLocalValue n σ (a * ρ) fun x =>
      𝒬.valueModOne cap (fun p => pad (p.1, x p.1) p.2) + (1 / 4 : ℝ) := by
  convert (𝒬.isEasy_keyedPatchModel sizes division.le spells).isLocalValue sizes with x
  have : NeZero ρ := ⟨sizes.input ▸ Nat.one_le_iff_ne_zero.1 (σ.one_le 40)⟩
  obtain ⟨lift, bij, lifts⟩ := 𝒬.exists_bijOn_keyedPatchModel g pad surface.formsMaps x
  refine (KeyedVertexModel.value_eq_valueModOne surface bij fun K hK =>
    ⟨(lifts K hK).1, fun small => ?_⟩).symm
  have few := calc 2 ^ g * #(lift K)
    _ ≤ 2 * (8 * (2 ^ k * v) + 2 ^ g * (2 ^ k * ρ) + 2 ^ k * (ρ + 1) * massBound g) := by
        grw [(lifts K hK).2, small]
    _ = 2 ^ k * (2 * (8 * v + 2 ^ g * ρ + (ρ + 1) * massBound g)) := by ring
    _ < 2 ^ k * (2 ^ g * a) := mul_lt_mul_of_pos_left division.load k.two_pow_pos
    _ = 2 ^ g * (2 ^ k * a) := mul_left_comm ..
  exact Nat.lt_of_mul_lt_mul_left few

end PlaneNet
