import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Diagonalization.SortedListing

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {k ρ c a v ℓ : ℕ} {σ : GrowthScale} {cap : Exponent c}

variable (k ρ c) in
abbrev TileRecord := Node k × Option (TileRow k ρ k c)

noncomputable abbrev TileRecord.row (r : TileRecord k ρ c) : TileRow k ρ k c :=
  r.2.getD (Classical.arbitrary _)

abbrev recordLetter (b : Bool) (r : TileRecord k ρ c) :
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := ((.inr r, b), fun _ => false)

abbrev tileLetter : PeriodicLetter k ρ k →
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := .map (.map .inl id) id

abbrev outerEnd (j : Node k) (x : Bits ρ) (i : Fin ρ) : PeriodicLetter k ρ k :=
  ((.inl (j, i), true), fun _ => x i)

variable {pad : TileRecord k ρ c → Bits ρ}

variable (pad) in
noncomputable def universal : KeyedVertexModel k c (Option (TileRow k ρ k c)) (TileRecord k ρ c)
    (Option (Node k)) (PeriodicEdge k ρ ⊕ TileRecord k ρ c) (Bits (k + 1)) where
  IsSite := fun (r, i) => i.isSome → r.2.isSome
  needs _ := {none}
  letters := fun (r, i) =>
    i.elim {recordLetter false r} fun j => .map tileLetter (r.row.lettersAt j).1
  outer r := univ.1.map (tileLetter <| outerEnd r.1 (pad r) ·) + {recordLetter true r}
  exponent := fun (r, i) => i.elim 0 fun _ => r.row.2

theorem isEasy_universal [HasCode (Fin ρ)] (sizes : HasEvaluatorSizes k ρ k a σ cap)
    (spells : HasCircuitOfLevel ℓ σ 50 pad) : (universal pad).IsEasy a ℓ σ := by
  have row_le : size (TileRow k ρ k c) ≤ σ 18 := sizes.size_tileRow_le
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  have leg_le : size (Fin ρ) ≤ σ 0 := sizes.leg
  obtain ⟨lt_a : ρ < a, a_le : a ≤ σ 60⟩ := sizes.items
  obtain rfl : σ 40 = ρ := sizes.input
  have letters : IsListed ℓ σ 300 (4 + 1) (universal pad).letters := by
    unfold universal TileRow.lettersAt
    first_order
  have outer : IsListed ℓ σ 300 (card (Fin (σ 40)) + 1) (universal pad).outer := by
    unfold universal
    first_order [spells]
  unfold universal
  exact
    { isSite := by first_order
      needs := ⟨1, by first_order⟩
      letters := ⟨_, le_rfl, letters⟩
      outer := ⟨_, by simpa using lt_a, outer⟩
      exponent := by first_order
      size_letter_le := by level
      size_site_le := le_mul_of_one_le_of_le (by omega) (by level) }

variable {α : PeriodicVertexModel k ρ k c}

theorem mem_iff_of_isConfiguration {M} (hM : (universal pad).IsConfiguration α M) (r) :
    (r, none) ∈ M ↔ α r.1 = r.2 := by
  let Supplied (b : Bool) := if b then α r.1 = r.2 else (r, none) ∈ M
  let letters := M.1.bind (universal pad).letters + ∑ j, (universal pad).outer (j, α j)
  have shown (b) : recordLetter b r ∈ letters ↔ Supplied b := by
    cases b <;> simp [letters, Supplied, universal, Multiset.mem_sum, Option.exists,
      Prod.ext_iff (x := r), eq_comm (a := r.2)]
  have across (b) (h : Supplied b) : Supplied !b :=
    (shown _).1 (apply_mem_of_excess_eq_zero hM.paired ((shown b).2 h))
  exact ⟨across false, across true⟩

section
variable (α) in
@[simps] def universalSite : Node k ⊕ α.Site ↪ TileRecord k ρ c × Option (Node k) where
  toFun := Sum.elim (fun τ => ((τ, α τ), none)) fun ⟨(j, τ), _⟩ => ((τ, α τ), j)
  inj' := by rintro (_ | _) (_ | _) <;> simp +contextual [Subtype.ext_iff, Prod.ext_iff]

def universalSites (K : Finset α.Site) := (univ.disjSum K).map (universalSite α)

theorem mem_universalSites {K : Finset α.Site} {r i} : (r, i) ∈ universalSites K ↔
    α r.1 = r.2 ∧ ∀ j ∈ i, ∃ present, ⟨(j, r.1), present⟩ ∈ K := by
  cases i <;> simp [universalSites, Prod.ext_iff]
  grind

local notation "legs" =>
  legLetters (constantString ∘ fun p => pad (Prod.fst p, α (Prod.fst p)) (Prod.snd p))

theorem excess_universalSites_eq_zero_iff {K} : excess flipLetter
    ((universalSites K).1.bind (universal pad).letters + ∑ j, (universal pad).outer (j, α j)) = 0 ↔
      K ∈ α.vertexModel.configurations legs := by
  let halves := ∑ j, ({recordLetter false (j, α j)} : Multiset _)
  let own : Multiset (PeriodicLetter k ρ k) := K.1.bind (α.vertexModel.lettersAt ·)
  have inner : (universalSites K).1.bind (universal pad).letters = halves + own.map tileLetter :=
    calc ∑ u ∈ universalSites K, (universal pad).letters u
      _ = halves + ∑ s ∈ K, Multiset.map tileLetter (α.vertexModel.lettersAt s) := by
          rw [universalSites, sum_map, sum_disjSum]
          rfl
      _ = halves + own.map tileLetter := congrArg _ (Multiset.map_bind ..).symm
  have records : halves.map flipLetter = ∑ j, {recordLetter true (j, α j)} :=
    Multiset.map_finsetSum ..
  have ends : (Multiset.map (tileLetter (c := c)) legs).map flipLetter =
      ∑ j, univ.1.map (tileLetter <| outerEnd j (pad (j, α j)) ·) :=
    calc _ = univ.1.map fun (j, i) => tileLetter (c := c) (outerEnd j (pad (j, α j)) i) := by
          simp only [dartLabelMultiset, Multiset.map_map]
          rfl
      _ = _ := by simpa only [← Multiset.bind_singleton] using! Fintype.sum_prod_type _
  have outer : ∑ j, (universal pad).outer (j, α j) =
      (halves + Multiset.map tileLetter legs).map flipLetter := by
    rw [Multiset.map_add, records, ends, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => add_comm ..
  have injective : (tileLetter (k := k) (ρ := ρ) (c := c)).Injective :=
    (Sum.inl_injective.prodMap Function.injective_id).prodMap Function.injective_id
  calc _ ↔ excess flipLetter (halves + own.map tileLetter) =
          excess flipLetter (halves + Multiset.map tileLetter legs) := by
        rw [inner, outer, map_add, excess_map_self flipLetter_flipLetter, add_neg_eq_zero]
    _ ↔ excess flipLetter own = excess flipLetter legs := by
        rw [map_add, map_add, add_right_inj]
        exact excess_map_eq_iff (fun _ => rfl) injective
    _ ↔ K ∈ α.vertexModel.configurations legs :=
        (VertexModel.mem_configurations (𝒮 := α.vertexModel)).symm

theorem bijOn_universalSites :
    Set.BijOn (universalSites (α := α)) (α.vertexModel.configurations legs)
      {M | (universal pad).IsConfiguration α M} := by
  refine ⟨fun K hK => ?maps, fun K _ K' _ eq => ?injective, fun M hM => ?onto⟩
  case maps =>
    have valid (r j) (mem : (r, some j) ∈ universalSites K) : r.2.isSome := by
      obtain ⟨known : α r.1 = r.2, inK⟩ := mem_universalSites.1 mem
      obtain ⟨present : (α r.1).isSome, -⟩ := inK j rfl
      rwa [← known]
    have closed (r i) (mem : (r, i) ∈ universalSites K) : (r, none) ∈ universalSites K := by
      simp [mem_universalSites, (mem_universalSites.1 mem).1]
    exact
      { valid := fun (r, i) mem some => valid r (i.get some) (by rwa [Option.some_get])
        closed := fun (r, i) mem => by simpa [universal] using closed r i mem
        paired := excess_universalSites_eq_zero_iff.2 hK }
  case injective =>
    have same : univ.disjSum K = univ.disjSum K' := map_injective (universalSite α) eq
    exact (disjSum_inj.1 same).2
  case onto =>
    let K := (M.preimage _ (universalSite α).injective.injOn).toRight
    have eq : universalSites K = M := by
      ext ⟨r, _ | j⟩
      ·
        simp [mem_universalSites, mem_iff_of_isConfiguration hM]
      ·
        refine mem_universalSites.trans ⟨by simp +contextual [K], fun mem => ?_⟩
        have mate : (r, none) ∈ M := hM.closed _ mem none (Multiset.mem_singleton_self _)
        have known : α r.1 = r.2 := (mem_iff_of_isConfiguration hM r).1 mate
        have present : r.2.isSome := hM.valid _ mem rfl
        simpa [K, known, present] using mem
    have hK : K ∈ α.vertexModel.configurations legs := by
      rw [← excess_universalSites_eq_zero_iff, eq]
      exact hM.paired
    exact ⟨K, hK, eq⟩

end

theorem exists_isLocalValue_add_quarter [HasCode (Fin ρ)]
    (sizes : HasEvaluatorSizes k ρ k a σ cap) (spells : HasCircuitOfLevel ℓ σ 50 pad)
    (fits : v + 1 < a) :
    ∃ Φ, IsLocalValue ℓ σ (a * ρ) Φ ∧ ∀ α : PeriodicVertexModel k ρ k c, α.IsSurface cap v →
      Φ α = α.valueModOne cap (fun p => pad (p.1, α p.1) p.2) + (1 / 4 : ℝ) := by
  refine ⟨_, (isEasy_universal sizes spells).isLocalValue sizes, fun α surface => ?_⟩
  have exponents (K : Finset α.Site) :
      ∑ u ∈ universalSites K, (universal pad).exponent u = ∑ s ∈ K, (α.tile s.val.2).2 := by
    simp [universalSites, universal]
  have few (K : Finset α.Site) (small : #K ≤ 2 ^ k * v) : #(universalSites K) < 2 ^ k * a :=
    calc _ = 2 ^ k + #K := by simp [universalSites]
      _ ≤ 2 ^ k * (v + 1) := by lia
      _ < 2 ^ k * a := mul_lt_mul_of_pos_left fits k.two_pow_pos
  exact congrArg (· + _) (KeyedVertexModel.value_eq_valueModOne surface bijOn_universalSites
    fun K _ => ⟨exponents K, few K⟩)

end PlaneNet
