import Gln.ForMathlib.Combinatorics.SurfaceMap.Defs

open Finset
open Fintype (card)

namespace PlaneNet

variable {E E' V : Type} {M : V → List (Dart E)} {out : List (Dart E)}

theorem Dart.flip_flip (d : Dart E) : d.flip.flip = d := by simp [Dart.flip]

theorem Dart.eq_or_eq_flip {d d' : Dart E} (h : d'.1 = d.1) : d' = d ∨ d' = d.flip :=
  (Bool.eq_or_eq_not d'.2 d.2).imp (Prod.ext h) (Prod.ext h)

@[simp] theorem map_sum_coe {V α β : Type} [Fintype V] (M : V → List α) (f : α → β) :
    (∑ v, Multiset.ofList (M v)).map f = ∑ v, .ofList ((M v).map f) :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

section Excess
variable {α β : Type} {σ : α → α} {τ : β → β} {f : α → β} {m o : Multiset α} {a : α}

open Classical in
noncomputable def excess (σ : α → α) : Multiset α →+ α → ℤ where
  toFun m a := m.count a - (m.map σ).count a
  map_zero' := by ext; simp
  map_add' m o := by ext; simp [add_sub_add_comm]

theorem excess_apply [DecidableEq α] (inv : σ.Involutive) (m a) :
    excess σ m a = m.count a - m.count (σ a) := by
  rw [← m.count_map_eq_count' _ inv.injective (σ a), inv]
  simp only [excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr!

theorem excess_flip [DecidableEq (Dart E)] (m) (d : Dart E) :
    excess Dart.flip m d = m.count d - m.count d.flip :=
  excess_apply Dart.flip_flip m d

theorem excess_flip_eq_zero [DecidableEq (Dart E)] {m} {d : Dart E} :
    excess Dart.flip m d = 0 ↔ m.count d.flip = m.count d := by
  rw [excess_flip]
  lia

theorem excess_eq_iff : excess σ m = excess σ o ↔ m + o.map σ = o + m.map σ := by
  classical
  simp only [funext_iff, Multiset.ext, excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.count_add, sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, Nat.cast_inj]

theorem excess_eq_zero : excess σ m = 0 ↔ m.map σ = m := by
  simpa [eq_comm (a := m)] using excess_eq_iff (σ := σ) (m := m) (o := 0)

theorem apply_mem_of_excess_eq_zero (h : excess σ m = 0) (ha : a ∈ m) : σ a ∈ m :=
  excess_eq_zero.1 h ▸ Multiset.mem_map_of_mem σ ha

theorem excess_map_self (inv : σ.Involutive) (m) : excess σ (m.map σ) = -excess σ m := by
  simp [excess, funext_iff, inv _]

theorem excess_map_eq (comm : f.Semiconj σ τ) (h : excess σ m = excess σ o) :
    excess τ (m.map f) = excess τ (o.map f) := by
  simpa [excess_eq_iff, comm _] using congr($(excess_eq_iff.1 h).map f)

theorem excess_map_eq_iff (comm : f.Semiconj σ τ) (inj : f.Injective) :
    excess τ (m.map f) = excess τ (o.map f) ↔ excess σ m = excess σ o := by
  rw [excess_eq_iff (σ := σ), ← Multiset.map_eq_map inj]
  simp [excess_eq_iff, comm _]

variable (inv : σ.Involutive)
include inv

theorem mem_or_mem_of_excess_eq (h : excess σ m = excess σ o) (ha : a ∈ m) : σ a ∈ m ∨ a ∈ o := by
  classical
  have counts := congrFun h a
  simp only [excess_apply inv, ← Multiset.count_pos] at counts ha ⊢
  lia

variable [DecidablePred (σ · ∉ m)] (nodup : m.Nodup)
include nodup

theorem excess_filter : excess σ (m.filter (σ · ∉ m)) = excess σ m := funext fun a => by
  classical
  simp only [excess_apply inv, Multiset.count_filter, Multiset.count_eq_of_nodup nodup, inv a]
  by_cases a ∈ m <;> by_cases σ a ∈ m <;> simp [*]

theorem eq_filter_of_excess_eq (h : excess σ m = excess σ o) (reduced : ∀ a ∈ o, σ a ∉ o) :
    o = m.filter (σ · ∉ m) := by
  classical
  ext a
  have counts := congrFun h a
  simp only [excess_apply inv, Multiset.count_filter, Multiset.count_eq_of_nodup nodup] at counts ⊢
  grind [reduced a, Multiset.count_eq_zero]

end Excess

section Words
open FreeGroup
variable {G : Type} [Group G] {θ θ' : E → G} {l m : List (Dart E)}

theorem conjClass_congr {g h : G} (conj : IsConj g h) : conjClass g = conjClass h :=
  Subtype.ext conj.conjugatesOf_eq

@[simp] theorem conjClass_one : conjClass (1 : G) = 1 :=
  Subtype.ext (Set.ext fun _ => isConj_one_right)

theorem conjClass_insert_le (a r b : G) :
    conjClass (a * r * b) ≤ conjClass (a * b) * conjClass r := by
  intro x hx
  obtain ⟨c, rfl⟩ := isConj_iff.1 hx
  exact ⟨_, isConj_iff.2 ⟨c, rfl⟩, _, isConj_iff.2 ⟨c * b⁻¹, rfl⟩, by group⟩

@[simp] theorem wordValue_nil (θ : E → G) : wordValue θ [] = 1 := by simp [wordValue]

@[simp] theorem wordValue_append (θ : E → G) (l m) :
    wordValue θ (l ++ m) = wordValue θ l * wordValue θ m := by simp [wordValue, ← mul_mk]

@[simp] theorem wordValue_cons (θ : E → G) (d m) :
    wordValue θ (d :: m) = (bif d.2 then θ d.1 else (θ d.1)⁻¹) * wordValue θ m := by
  simp [wordValue]

theorem wordValue_flatMap {α : Type} (l : List α) (f : α → List (Dart E)) :
    wordValue θ (l.flatMap f) = (l.map (wordValue θ <| f ·)).prod := by
  induction l <;> simp [*]

theorem wordValue_congr (h : ∀ d ∈ l, θ d.1 = θ' d.1) : wordValue θ l = wordValue θ' l := by
  induction l <;> simp_all [-Prod.forall]

theorem wordValue_update [DecidableEq E] {d : Dart E} {g} (h : d ∉ l)
    (h' : d.flip ∉ l) : wordValue (Function.update θ d.1 g) l = wordValue θ l :=
  wordValue_congr fun _ ha => Function.update_of_ne (by grind [Dart.eq_or_eq_flip]) ..

theorem wordValue_ite (p : E → Prop) [DecidablePred p] (θ : E → G) (l : List (Dart E)) :
    wordValue (fun a => if p a then θ a else 1) l = wordValue θ (l.filter (p ·.1)) := by
  induction l <;> grind [wordValue_cons, wordValue_nil, inv_one, one_mul]

theorem isConj_wordValue (θ : E → G) (h : l ~r m) : IsConj (wordValue θ l) (wordValue θ m) := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 h
  refine isConj_iff.2 ⟨wordValue θ (l.drop n), ?_⟩
  rw [List.rotate_eq_drop_append_take hn, mul_inv_eq_iff_eq_mul, ← wordValue_append,
    ← wordValue_append, List.append_assoc, l.take_append_drop]

theorem wordValue_reverse_map_flip (θ : E → G) (l : List (Dart E)) :
    wordValue θ (l.map Dart.flip).reverse = (wordValue θ l)⁻¹ := by
  induction l with
  | nil => simp
  | cons d l ih => cases h : d.2 <;> simp [ih, Dart.flip, h]

theorem wordValue_map {f : Dart E → Dart E'} (comm : f.Semiconj Dart.flip Dart.flip) (θ : E' → G)
    (l : List (Dart E)) :
    wordValue θ (l.map f) = wordValue (fun a => wordValue θ [f (a, true)]) l := by
  induction l with
  | nil => simp
  | cons d l ih =>
    obtain ⟨a, _ | _⟩ := d
    · have partner : f (a, false) = (f (a, true)).flip := comm (a, true)
      cases h : (f (a, true)).2 <;> simp [ih, partner, Dart.flip, h]
    · simp [ih]

theorem wordValue_eq_one {θ : E → G} {l : List (Dart E)} (h : ∀ d ∈ l, θ d.1 = 1) :
    wordValue θ l = 1 := by
  induction l <;> simp_all [-Prod.forall]

theorem conjClass_mul_le (g h : G) : conjClass (g * h) ≤ conjClass g * conjClass h := by
  simpa using conjClass_insert_le g h 1

theorem conjClass_prod_le (l : List G) : conjClass l.prod ≤ (l.map conjClass).prod := by
  induction l with
  | nil => simp
  | cons g l ih => grw [List.prod_cons, conjClass_mul_le, ih, List.map_cons, List.prod_cons]

theorem one_le_commutators : 1 ≤ commutators G :=
  Set.one_subset.2 (one_mem_commutatorSet G)

theorem conjClass_mul_conjClass_inv_le (g : G) : conjClass g * conjClass g⁻¹ ≤ commutators G := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, rfl⟩ := isConj_iff.1 hx
  obtain ⟨b, rfl⟩ := isConj_iff.1 hy
  exact ⟨a * g * a⁻¹, b * a⁻¹, by simp only [commutatorElement_def]; group⟩

theorem IsDisc.genusLE [Fintype V] (disc : IsDisc M out) : GenusLE M 0 := fun G _ θ trivial => by
  have legs : wordValue θ out = 1 := wordValue_eq_one fun d hd =>
    trivial d.flip (not_exists.1 ((disc.mem_out d).1 hd).2)
  simpa [legs] using disc.planar θ

theorem IsPlanar.wordValue_eq [Fintype V] {G : Type} [CommGroup G]
    (h : IsPlanar M out) (θ : E → G) :
    wordValue θ out = ∏ v, wordValue θ (M v) := by
  have single (g : G) : (conjClass g).1 = {g} := Set.ext fun _ => isConj_iff_eq.trans eq_comm
  let classes : G →* CentralSet G :=
    ⟨⟨conjClass, conjClass_one⟩, fun g h => Subtype.ext (by simp [single])⟩
  have le : conjClass (wordValue θ out) ≤ conjClass (∏ v, wordValue θ (M v)) :=
    (h θ).trans_eq (map_prod classes ..).symm
  exact (isConj_iff_eq.1 (le (IsConj.refl _))).symm

theorem IsPlanar.excess_eq [Fintype V] (h : IsPlanar M out) :
    excess Dart.flip (dartsOf M) = excess Dart.flip out := funext fun d => by
  let θ (a : E) : Multiplicative ℤ := .ofAdd (excess Dart.flip {(a, true)} d)
  have value (l) : (wordValue θ l).toAdd = excess Dart.flip l d := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have partner : excess Dart.flip {(x.1, false)} = -excess Dart.flip {(x.1, true)} :=
        excess_map_self Dart.flip_flip {(x.1, true)}
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add]
      obtain ⟨a, _ | _⟩ := x <;> simp [θ, ih, partner]
  simpa [value] using congr(Multiplicative.toAdd $(h.wordValue_eq θ)).symm

end Words

theorem nodup_dartsOf [Fintype V] :
    (dartsOf M).Nodup ↔ (∀ v, (M v).Nodup) ∧ ∀ u v d, d ∈ M u → d ∈ M v → u = v := by
  refine Multiset.nodup_bind.trans (and_congr (by simp) ⟨fun h u v d hu hv => ?_, fun h => ?_⟩)
  · exact by_contra fun ne => Multiset.disjoint_left.1 (h.forall (mem_univ u) (mem_univ v) ne) hu hv
  · exact univ.nodup.pairwise fun u _ v _ ne =>
      Multiset.disjoint_left.2 fun hu hv => ne (h u v _ hu hv)

variable (M) in
noncomputable def vertexOf [Nonempty V] (d : Dart E) : V := Classical.epsilon (d ∈ M ·)

theorem vertexOf_eq [Fintype V] [Nonempty V] {v d} (nodup : (dartsOf M).Nodup) (hd : d ∈ M v) :
    vertexOf M d = v :=
  (nodup_dartsOf.1 nodup).2 _ _ d (Classical.epsilon_spec (p := (d ∈ M ·)) ⟨v, hd⟩) hd

theorem fst_apply_eq_of_semiconj_flip {f : Dart E → Dart E'} (comm : f.Semiconj Dart.flip Dart.flip)
    (d : Dart E) : (f d).1 = (f (d.1, false)).1 := by
  obtain ⟨a, _ | _⟩ := d
  · rfl
  · exact congr($(comm (a, false)).1)

end PlaneNet

