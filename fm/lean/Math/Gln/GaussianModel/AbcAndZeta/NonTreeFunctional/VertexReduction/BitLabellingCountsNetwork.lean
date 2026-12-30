import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Defs
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.ChordMultigraphsNetwork

open Finset Classical
open Fintype (card)

namespace PlaneNet

open VertexModel

theorem isNetwork_card {U C X Ω : Type} [Fintype U] [DecidableEq U] [Fintype C] [Fintype Ω]
    {ends : C → Sym2 U} {bits : Ω → C → Bool} (injective : bits.Injective)
    {Solves : (U → X) → Ω → Prop} [∀ x, DecidablePred (Solves x)] (glue : ∀ x (z : C → Bool),
      (∀ u, ∃ x' y', Solves x' y' ∧ x u = x' u ∧ ∀ c, u ∈ ends c → z c = bits y' c) →
        ∃ y, Solves x y ∧ bits y = z) :
    IsNetwork (∑ c, {ends c}) fun x => #{y | Solves x y} := by
  let test (u a) (z : C → Bool) :=
    ∃ x' y', Solves x' y' ∧ a = x' u ∧ ∀ c, u ∈ ends c → z c = bits y' c
  have accepted (x z) :
      (∀ u, test u (x u) (bitsAt ends u z)) ↔ z ∈ image bits {y | Solves x y} := by
    suffices (∀ u, test u (x u) z) ↔ ∃ y, Solves x y ∧ bits y = z by
      simpa +contextual [test, bitsAt]
    exact ⟨glue x z, fun ⟨y, solves, eq⟩ u => ⟨x, y, solves, rfl, by simp [eq]⟩⟩
  refine (isNetwork_iff rfl).2 ⟨test, funext fun x => ?_⟩
  simp only [acceptedCount, accepted, Circuit.propIndicator_eq_ite, sum_boole, filter_univ_mem,
    card_image_of_injective _ injective]

variable {E V D : Type} [Fintype V] {M : V → List (Dart E)} {𝒮 : VertexModel E D} {q : ℕ}
  {port : Fin q → Dart E}

namespace IsCombinatorialMap
variable (map : IsCombinatorialMap M (.ofFn port))
include map

theorem exists_watcher [DecidableEq V] [Nonempty V] (deg : ∀ v, (M v).length ≤ 4) :
    ∃ watcher : E → Fin q ⊕ V, (∀ i, watcher (port i).1 = .inl i) ∧
      ∀ u, #{p : Σ v, (M v).toFinset | u = .inr p.1 ∨ u = watcher p.2.val.1} ≤ 8 := by
  let edges : Fin q ⊕ V → List E := Sum.elim ([port · |>.1]) fun v => (M v).map (·.1)
  let watcher : E → Fin q ⊕ V :=
    Function.extend (port · |>.1) .inl fun a => .inr (epsilon fun v => a ∈ edges (.inr v))
  have outer (i) : watcher (port i).1 = .inl i := map.injective_boundary_dart_edge.extend_apply ..
  have watches (v d) (hd : d ∈ M v) : d.1 ∈ edges (watcher d.1) := by
    by_cases leg : ∃ i, (port i).1 = d.1
    · obtain ⟨i, eq⟩ := leg
      simp [← eq, outer, edges]
    · rw [show watcher d.1 = _ from Function.extend_apply' _ _ _ leg]
      exact epsilon_spec (p := fun v => d.1 ∈ edges (.inr v)) ⟨v, List.mem_map_of_mem hd⟩
  refine ⟨watcher, outer, fun u => ?_⟩
  have four : (edges u).length ≤ 4 := by cases u <;> simp [edges, deg]
  calc _ ≤ #((edges u).toFinset ×ˢ (univ : Finset Bool)) := by
        refine card_le_card_of_injOn (·.2) (fun ⟨v, d, hd⟩ near => ?maps) ?injective
        case maps =>
          have mem := List.mem_toFinset.1 hd
          obtain rfl | rfl : u = .inr v ∨ u = watcher d.1 := by simpa using near
          · simpa [edges, -Prod.exists] using ⟨d, mem, rfl⟩
          · simpa using watches v d mem
        rintro ⟨v, d, hd⟩ - ⟨v', d', hd'⟩ - ⟨⟩
        obtain rfl : v = v' :=
          (nodup_dartsOf.1 map.nodup_darts).2 v v' d (by simpa using hd) (by simpa using hd')
        rfl
    _ ≤ 8 := by
        grw [card_product, List.toFinset_card_le, four]
        rfl

theorem exists_isSmallNetwork [DecidableEq V] [Nonempty V] [Nonempty D] {Y : V → Type}
    [∀ v, Fintype (Y v)] {l B n : ℕ} (deg : ∀ v, (M v).length ≤ 4) (hB : q + card V ≤ B)
    (hn : 8 * l ≤ n / 2) (choices : ∀ v, card (Y v) ≤ 2 ^ l) {site : ∀ v, Y v → 𝒮.Site}
    (darts : ∀ v y, 𝒮.darts (site v y) = M v) (t : ∀ v, Y v → Prop) :
    ∃ F, IsSmallNetwork B n q F ∧ ∀ x, F (.ofFn x) =
      #{y : ∀ v, Y v | 𝒮.HasEdgeData port x (univ.1.map fun v => site v (y v)) ∧
        ∀ v, t v (y v)} := by
  obtain ⟨watcher, outer, eight⟩ := map.exists_watcher deg
  let e : Fin q ⊕ V ≃ _ := ((Equiv.refl _).sumCongr (Fintype.equivFin V)).trans finSumFinEquiv
  obtain ⟨code⟩ : Nonempty (∀ v, Y v ↪ Fin l → Bool) :=
    Classical.nonempty_pi.2 fun v => Function.Embedding.nonempty_of_card_le
      (by simpa using choices v)
  let Chord := (Σ v, (M v).toFinset) × Fin l
  let ends : Chord → Sym2 _ := fun (⟨v, d⟩, _) => s(e (.inr v), e (watcher d.val.1))
  let bits (y : ∀ v, Y v) : Chord → Bool := fun (⟨v, _⟩, j) => code v (y v) j
  have few (u) : degree (e u) (∑ c, {ends c}) ≤ n / 2 :=
    calc _ = #(({p : Σ v, (M v).toFinset | u = .inr p.1 ∨ u = watcher p.2.val.1} : Finset _) ×ˢ
          (univ : Finset (Fin l))) := by
          simp only [map_sum, degree_singleton, ← card_filter]
          congr 1 with ⟨p, j⟩
          simp [ends, Chord]
      _ ≤ n / 2 := by grw [card_product, eight, card_fin, hn]
  have received {y y' u} (same : ∀ c, e u ∈ ends c → bits y c = bits y' c) (v d) (hd : d ∈ M v)
      (near : u = .inr v ∨ u = watcher d.1) : y v = y' v :=
    (code v).injective (funext fun j => same (⟨v, d, List.mem_toFinset.2 hd⟩, j) (by simpa [ends]))
  have injective : bits.Injective := fun y y' eq => funext fun v => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (𝒮.lettersAt_ne_nil (site v (y v)))
    exact received (fun c _ => congrFun eq c) v c.1 (darts v _ ▸ List.mem_map_of_mem hc) (.inl rfl)
  inhabit D
  let Solves (x : _ → Option D) (y : ∀ v, Y v) :=
    𝒮.HasEdgeData port (fun i => (x (e (.inl i))).get!)
      (univ.1.map fun v => site v (y v)) ∧ ∀ v, t v (y v)
  suffices network : IsNetwork (∑ c, {ends c}) fun x => #{y | Solves x y} from
    ⟨_, ⟨_, ⟨le_self_add, hB⟩, _, e.surjective.forall.2 few, _, network, rfl⟩, by simp [Solves, e]⟩
  refine isNetwork_card injective fun x z confused => ?_
  choose x' y' solves input choice using e.surjective.forall.1 confused
  let y (v) := y' (.inr v) v
  have spelt : bits y = z :=
    funext fun (⟨v, d⟩, j) => (choice (.inr v) (⟨v, d⟩, j) (Sym2.mem_mk_left ..)).symm
  have agrees (v d) (hd : d ∈ M v) : y v = y' (watcher d.1) v :=
    received (fun c hc => spelt ▸ choice _ c hc) v d hd (.inr rfl)
  choose η inside outside using fun u => (solves u).1
  refine ⟨y, ⟨⟨fun a => η (watcher a) a, ?_, by simp [outside, outer, input]⟩,
    fun v => (solves _).2 v⟩, spelt⟩
  refine Multiset.forall_mem_map_iff.2 fun v _ c hc => ?_
  rw [agrees v c.1 (darts .. ▸ List.mem_map_of_mem hc)] at hc
  exact inside _ _ (Multiset.mem_map_of_mem _ (mem_univ_val v)) c hc

end IsCombinatorialMap

end PlaneNet
