import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Diagonalization.Reading
import Gln.ForMathlib.Circuit.FirstOrder
import Gln.ForMathlib.Circuit.Sorting
import Gln.ForMathlib.Circuit.SortedArray

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {k ρ n c a v ℓ : ℕ} {σ : GrowthScale} {cap : Exponent c} {α S I E D : Type}

variable (k c α S I E D) in
structure KeyedVertexModel where
  IsSite : S × I → Prop
  needs : S → Multiset I
  letters : S × I → Multiset (Dart E × D)
  outer : Node k × α → Multiset (Dart E × D)
  exponent : S × I → TermCode k c

variable (k ρ n a σ cap) in
structure HasEvaluatorSizes [HasCode (Fin ρ)] : Prop where
  short : k ≤ σ 0 ∧ n ≤ σ 0 ∧ c ≤ σ 0
  input : σ 40 = ρ
  leg : size (Fin ρ) ≤ σ 0
  items : a ∈ Set.Ioc ρ (σ 60)
  halves : cap 0 ≤ (2 ^ k * σ 70 : ℕ)
  nodes : σ 80 ≤ 2 ^ k

theorem HasEvaluatorSizes.mul_le [HasCode (Fin ρ)] (sizes : HasEvaluatorSizes k ρ n a σ cap) :
    2 ^ k * σ 70 ≤ 2 ^ (4 * k) :=
  calc 2 ^ k * σ 70 ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ (le_trans (by level) sizes.nodes)
    _ = 2 ^ (k + k) := (pow_add ..).symm
    _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right two_pos (by omega)

namespace KeyedVertexModel
variable [HasCode α] [HasCode S] [HasCode I] [HasCode E] [HasCode D]
    (𝓘 : KeyedVertexModel k c α S I E D)

def mates (u : S × I) : Multiset (S × I) := (𝓘.needs u.1).map (u.1, ·)

omit [HasCode α] [HasCode S] [HasCode I] [HasCode E] [HasCode D] in
@[mk_iff] structure IsConfiguration (x : Node k → α) (M : Finset (S × I)) : Prop where
  valid : ∀ u ∈ M, 𝓘.IsSite u
  closed : ∀ u ∈ M, ∀ i ∈ 𝓘.needs u.1, (u.1, i) ∈ M
  paired : excess flipLetter (M.1.bind 𝓘.letters + ∑ j, 𝓘.outer (j, x j)) = 0

noncomputable local instance instFintypeProd : Fintype (S × I) := .ofFinite _

variable (a cap) in
noncomputable def value (x : Node k → α) : UnitAddCircle :=
  ∑ M with 𝓘.IsConfiguration x M ∧ #M < 2 ^ k * a,
    TermCode.read cap (∑ u ∈ M, 𝓘.exponent u)

variable (ℓ σ a) in
structure IsEasy : Prop where
  isSite : HasCircuitOfLevel ℓ σ 900 𝓘.IsSite
  needs : ∃ Q, IsListed ℓ σ 300 Q 𝓘.needs
  letters : ∃ Q ≤ 5, IsListed ℓ σ 300 Q 𝓘.letters
  outer : ∃ Q ≤ a, IsListed ℓ σ 300 Q 𝓘.outer
  exponent : HasCircuitOfLevel ℓ σ 170 𝓘.exponent
  size_letter_le : size (Dart E × D) ≤ σ 36
  size_site_le : size (S × I) ≤ a * σ 39

variable {𝓘}

@[fun_prop] theorem _root_.PlaneNet.hasCircuitOfLevel_flip {t} :
    HasCircuitOfLevel ℓ σ (t + 3) (Dart.flip : Dart E → _) :=
  .prodMk (.fst .id) (.table₂ (fun a _ => !a) (.snd .id) (.snd .id))

noncomputable abbrev order (S I : Type) [HasCode S] [HasCode I] : LinearOrder (S × I) :=
  @Prod.Lex.instLinearOrder S I (codeOrder S) (codeOrder I)

attribute [local instance] order

omit [HasCode α] in
theorem value_eq_sum_blocks (x : Node k → α) : 𝓘.value (a + 1) cap x =
    ∑ ω : Node k → Fin (a + 1) → Option (S × I) with
      (∀ j, IsBlock 𝓘.mates j (ω j) (ω (j + 1) 0) ∧ ∀ u ∈ items (ω j), 𝓘.IsSite u) ∧
        excess flipLetter (∑ j, ((items (ω j)).bind 𝓘.letters + 𝓘.outer (j, x j))) = 0,
      TermCode.read cap (∑ j, ((items (ω j)).map 𝓘.exponent).sum) := by
  let := codeOrder S
  let := codeOrder I
  have convex (t w : S ×ₗ I) (mate : w ∈ 𝓘.mates t) : ∀ u ∈ Set.uIcc t w, w ∈ 𝓘.mates u := by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 mate
    intro u between
    have same : u.1 = t.1 := by
      obtain ⟨le, ge⟩ | ⟨le, ge⟩ := Set.mem_uIcc.1 between <;>
        exact le_antisymm (Prod.Lex.monotone_fst _ _ ge :) (Prod.Lex.monotone_fst _ _ le :)
    simpa only [mates, same] using mate
  let f (m : Multiset (S × I)) :=
    if (∀ u ∈ m, 𝓘.IsSite u) ∧ excess flipLetter (m.bind 𝓘.letters + ∑ j, 𝓘.outer (j, x j)) = 0
    then TermCode.read cap (m.map 𝓘.exponent).sum else 0
  calc 𝓘.value (a + 1) cap x
    _ = ∑ M : Finset (S × I) with #M < 2 ^ k * (a + 1) ∧ ∀ t ∈ M, ∀ w ∈ 𝓘.mates t, w ∈ M,
          f M.1 := by
        simp only [value, f, ← sum_filter, filter_filter, isConfiguration_iff, mates,
          Multiset.forall_mem_map_iff]
        exact sum_congr (filter_congr fun M _ => by tauto) fun _ _ => rfl
    _ = ∑ ω : Node k → Fin (a + 1) → _ with ∀ j, IsBlock 𝓘.mates j (ω j) (ω (j + 1) 0),
          f (∑ j, items (ω j)) := by convert (sum_isBlock (T := S × I) convex f).symm
    _ = _ := by
        have split (ω : Node k → Fin (a + 1) → _) : (∑ j, items (ω j)).bind 𝓘.letters =
            ∑ j, (items (ω j)).bind 𝓘.letters := Multiset.bind_assoc
        simp only [f, ← sum_filter, filter_filter, split, sum_add_distrib, Multiset.map_finsetSum,
          Multiset.sum_sum]
        exact sum_congr (filter_congr fun ω _ => by grind [Multiset.mem_sum]) fun _ _ => rfl

theorem IsEasy.hasCircuitOfLevel_isBlock (easy : 𝓘.IsEasy (a + 1) ℓ σ) (few : a + 1 ≤ σ 60)
    (hk : k ≤ σ 0) : HasCircuitOfLevel ℓ σ 900
      fun ((j, m, next) : Node k × (Fin (a + 1) → _) × _) => IsBlock 𝓘.mates j m next := by
  have short : size (S × I) ≤ σ 61 := easy.size_site_le.trans (by level)
  have ⟨key, index⟩ : size S ≤ σ 61 ∧ size I ≤ σ 61 := by grind [size_prod]
  have places : a ≤ σ 60 := by omega
  let := codeOrder S
  let := codeOrder I
  let Less := (order S I).lt
  have less : HasCircuitOfLevel ℓ σ 200 fun z : _ × _ => (order S I).lt z.1 z.2 := by
    have lt_iff (u v) : (order S I).lt u v ↔ u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 < v.2 := Prod.Lex.lt_iff
    have keys := HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) key
    have indices := HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) index
    simp only [lt_iff]
    first_order [keys, indices]
  have neighbours : HasCircuitOfLevel ℓ σ 600 fun ((last, u, v) : Prop × Option _ × Option _) =>
      PassesNeighbourTest 𝓘.mates last u v := by
    let Outside (u v : Option (S × I)) (t : S × I) :=
      ∀ w ∈ (𝓘.needs t.1).map (t.1, ·), (∃ p ∈ u, ¬Less p w) ∨ ∃ q ∈ v, ¬Less w q
    have formula (last u v) : PassesNeighbourTest 𝓘.mates last u v ↔
        (last → u = none) ∧ (¬last → ∀ q ∈ v, ∃ p ∈ u, Less p q) ∧
          (∀ t ∈ u, Outside u v t) ∧ ∀ t ∈ v, Outside u v t := by
      simp only [passesNeighbourTest_iff, IsBefore, or_imp, forall_and, mates, Outside, Less,
        ← @not_lt _ (order S I)]
    obtain ⟨Q, needs : IsListed ℓ σ 300 Q 𝓘.needs⟩ := easy.needs
    simp only [formula]
    first_order [needs, less]
  have block : HasCircuitOfLevel ℓ σ 900 fun ((j, m, next) : Node k × (Fin (a + 1) → _) × _) =>
      (∀ i : Fin a, PassesNeighbourTest 𝓘.mates False (m i.castSucc) (m i.succ)) ∧
        PassesNeighbourTest 𝓘.mates (j + 1 = 0) (m (.last a)) next := by first_order [neighbours]
  simpa only [isBlock_iff] using block

omit [HasCode α] in
theorem value_eq_sum_certified {Y : Type} [Fintype Y] (x : Node k → α)
    {Accepts : (Node k → Fin (a + 1) → Option (S × I)) → (Node k → Y) → Prop}
    {run : (Node k → Fin (a + 1) → Option (S × I)) → Node k → Y}
    (accepts : ∀ ω y, Accepts ω y ↔
      excess flipLetter (∑ j, ((items (ω j)).bind 𝓘.letters + 𝓘.outer (j, x j))) = 0 ∧
        y = run ω) :
    𝓘.value (a + 1) cap x = ∑ z : Node k → (Fin (a + 1) → Option (S × I)) × Y with
      (∀ j, IsBlock 𝓘.mates j (z j).1 ((z (j + 1)).1 0) ∧ ∀ u ∈ items (z j).1, 𝓘.IsSite u) ∧
        Accepts (Prod.fst ∘ z) (Prod.snd ∘ z),
      TermCode.read cap (∑ j, ((items (z j).1).map 𝓘.exponent).sum) := by
  rw [value_eq_sum_blocks]
  refine sum_bij (fun ω _ => Function.prod ω (run ω)) ?mem ?injective ?onto fun _ _ => rfl <;>
    simp only [mem_filter_univ, accepts]
  case mem => exact fun ω ⟨blocks, pairs⟩ => ⟨blocks, pairs, rfl⟩
  case injective => exact fun ω _ ω' _ eq => congr(Prod.fst ∘ $eq)
  case onto =>
    intro z ⟨blocks, pairs, (certified : Prod.snd ∘ z = run (Prod.fst ∘ z))⟩
    refine ⟨Prod.fst ∘ z, ⟨blocks, pairs⟩, ?_⟩
    rw [← certified]
    rfl

theorem IsEasy.isLocalValue [HasCode (Fin ρ)] (easy : 𝓘.IsEasy a ℓ σ)
    (sizes : HasEvaluatorSizes k ρ n a σ cap) :
    IsLocalValue ℓ σ (a * ρ) fun x => 𝓘.value a cap x + (1 / 4 : ℝ) := by
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  obtain ⟨le_a : ρ < a, a_le : a ≤ σ 60⟩ := sizes.items
  obtain rfl : σ 40 = ρ := sizes.input
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le_a)
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  have short : size (S × I) ≤ σ 61 := easy.size_site_le.trans (by level)
  let Ω := Fin (a + 1) → Option (S × I)
  obtain ⟨b, b_le, listed⟩ : ∃ b ≤ (a + 1) * 5 + (a + 1), IsListed ℓ σ 400 b
      fun ((j, x, m) : Node k × α × Ω) => (items m).bind 𝓘.letters + 𝓘.outer (j, x) := by
    obtain ⟨Q, Q_le, letters⟩ := easy.letters
    obtain ⟨Q', Q'_le, outer⟩ := easy.outer
    exact ⟨card (Fin (a + 1)) * Q + Q', by grw [Fintype.card_fin, Q_le, Q'_le],
      by first_order [letters, outer]⟩
  have wide : b ≤ σ 62 := b_le.trans (by level)
  obtain ⟨Y, _, T, run, coded, sorts, paired⟩ := exists_isLocal_map_sum_eq listed
    (f := flipLetter) (by first_order) (by level) (sizes.nodes.trans' (by level))
  have := Fintype.ofFinite Y
  have brief : size Y ≤ σ 70 := coded.trans (by level)
  let R := fun ((j, (_, m, _), next, p) : Node k × (α × Ω × Y) × Option (S × I) × Prop) =>
    (IsBlock 𝓘.mates j m next ∧ ∀ u ∈ items m, 𝓘.IsSite u) ∧ p
  have tests : HasCircuitOfLevel ℓ σ 940 R := by
    first_order [easy.hasCircuitOfLevel_isBlock a_le hk, easy.isSite]
  let sorting := fun ((_, x, m, y) : Node k × α × Ω × Y) => ((x, m), y)
  let first := fun ((_, m, _) : α × Ω × Y) => m 0
  let Passes (z : Node k → α × Ω × Y) (j) :=
    R (j, z j, first (z (j + 1)), T (fun i => sorting (i, z i)) j)
  have test : IsLocal ℓ σ 950 (size Y + size (Option (S × I))) (σ 38) Passes :=
    sorts.extend (by first_order) (by first_order) tests le_rfl 1
  have fits : size Y + size (Option (S × I)) + σ 10 ≤ (a + 1) * σ 40 :=
    calc _ ≤ (a + 1) * ((4 * k ^ 2 + 1) * 12 * (1 + σ 36) + (1 + σ 10) + σ 39) := by
          grw [coded, size_option, letter, easy.size_site_le, b_le]
          lia
      _ ≤ _ := Nat.mul_le_mul_left _ (by level)
  have terms : HasCircuitOfLevel ℓ σ 300 fun m : Ω × Y => ((items m.1).map 𝓘.exponent).sum := by
    first_order [easy.exponent]
  have value_eq (x) : 𝓘.value (a + 1) cap x =
      ∑ z : Node k → Ω × Y with ∀ j, Passes (Function.prod x z) j,
        TermCode.read cap (∑ j, ((items (z j).1).map 𝓘.exponent).sum) := by
    simp only [← excess_eq_zero] at paired
    rw [value_eq_sum_certified x fun ω => paired (Function.prod x ω)]
    exact sum_congr (by ext; simp only [mem_filter_univ]; exact forall_and.symm) fun _ _ => rfl
  simp only [value_eq]
  convert isLocalValue_read hk sizes.mul_le (by level) test fits terms hc sizes.halves

omit [HasCode α] [HasCode E] [HasCode D] in
theorem value_eq_valueModOne {𝒬 : PeriodicVertexModel k ρ n c} (surface : 𝒬.IsSurface cap v)
    {x : Node k → α} {y} {lift}
    (bij : Set.BijOn lift (𝒬.vertexModel.configurations (legLetters (constantString ∘ y)))
      {M | 𝓘.IsConfiguration x M})
    (lifts : ∀ K ∈ 𝒬.vertexModel.configurations (legLetters (constantString ∘ y)),
      ∑ u ∈ lift K, 𝓘.exponent u = ∑ s ∈ K, (𝒬.tile s.val.2).2 ∧
        (#K ≤ 2 ^ k * v → #(lift K) < 2 ^ k * a)) :
    𝓘.value a cap x = 𝒬.valueModOne cap y := by
  let C := 𝒬.vertexModel.configurations (legLetters (constantString ∘ y))
  let small := {K ∈ C | #(lift K) < 2 ^ k * a}
  have image : ({M | 𝓘.IsConfiguration x M ∧ #M < 2 ^ k * a} : Finset _) = small.image lift := by
    ext M
    have onto : 𝓘.IsConfiguration x M ↔ ∃ K ∈ C, lift K = M := (Set.ext_iff.1 bij.image_eq M).symm
    grind
  have negligible (K) (hK : K ∈ C) (ne : 𝒬.weight cap K ≠ 0) : #(lift K) < 2 ^ k * a := by
    have few : #K ≤ 2 ^ k * v := not_lt.1 fun many => ne (surface.capped K many)
    exact (lifts K hK).2 few
  calc 𝓘.value a cap x
    _ = ∑ M ∈ small.image lift, TermCode.read cap (∑ u ∈ M, 𝓘.exponent u) := by rw [value, image]
    _ = ∑ K ∈ small, TermCode.read cap (∑ u ∈ lift K, 𝓘.exponent u) :=
        sum_image (bij.injOn.mono (filter_subset ..))
    _ = ∑ K ∈ small, 𝒬.weight cap K :=
        sum_congr rfl fun K hK => by rw [(lifts K (mem_filter.1 hK).1).1]
    _ = 𝒬.valueModOne cap y := sum_filter_of_ne negligible

end KeyedVertexModel

theorem HasEvaluatorSizes.size_tileRow_le [HasCode (Fin ρ)]
    (sizes : HasEvaluatorSizes k ρ n a σ cap) : size (TileRow k ρ n c) ≤ σ 18 := by
  obtain ⟨⟨hk, hn, hc⟩, -, leg, -⟩ := sizes
  level

end PlaneNet
