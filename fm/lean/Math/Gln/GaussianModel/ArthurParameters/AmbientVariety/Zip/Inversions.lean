import Mathlib

noncomputable section

namespace ArthurParameters.Ambient.Zip

open Finset Module

section

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] {P Q R P' Q' : Submodule K V}

def rel (P Q : Submodule K V) : ℕ := finrank K (P.map Q.mkQ)

theorem finrank_map_add (f : V →ₗ[K] W) (P : Submodule K V) : finrank K (P.map f) + finrank K ↥(P ⊓ f.ker) = finrank K P := by
  rw [← (f.domRestrict P).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq P, Submodule.map_comap_subtype]

theorem rel_add (P Q : Submodule K V) : rel P Q + finrank K ↥(P ⊓ Q) = finrank K P := by rw [← finrank_map_add Q.mkQ P, Q.ker_mkQ, rel]

theorem rel_eq (f : V →ₗ[K] W) (h : ∀ x ∈ P, x ∈ Q ↔ f x = 0) : rel P Q = finrank K (P.map f) := by
  have := rel_add P Q
  rw [← finrank_map_add f P, show P ⊓ Q = P ⊓ f.ker from SetLike.ext fun x => and_congr_right (h x)] at this; omega

theorem rel_split (h : Q ≤ R) : rel P Q = rel P R + rel (P ⊓ R) Q := by
  have := rel_add P Q; have := rel_add P R; have := rel_add (P ⊓ R) Q
  rw [inf_assoc, inf_eq_right.2 h] at this; omega

theorem rel_le {ι : Type} [Fintype ι] (v : ι → V) (h : P ≤ Q ⊔ .span K (.range v)) : rel P Q ≤ Fintype.card ι := by
  refine (Submodule.finrank_mono ?_).trans (finrank_range_le_card (Q.mkQ ∘ v))
  rwa [Set.range_comp, Submodule.span_image, Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ]

theorem exists_rel (P Q : Submodule K V) : ∃ v : Fin (rel P Q) → V, P ≤ Q ⊔ .span K (.range v) := by
  let b := finBasis K (P.map Q.mkQ)
  obtain ⟨v, e⟩ : ∃ v : Fin (rel P Q) → V, Q.mkQ ∘ v = Submodule.subtype _ ∘ b := Q.mkQ_surjective.comp_left _
  refine ⟨v, ?_⟩
  rw [← Submodule.comap_map_mkQ, ← Submodule.map_le_iff_le_comap, ← Submodule.span_image, ← Set.range_comp, e]
  erw [Set.range_comp, Submodule.span_image, b.span_eq]; simp

theorem rel_triangle (P Q R : Submodule K V) : rel P R ≤ rel P Q + rel Q R := by
  obtain ⟨⟨v, a⟩, w, b⟩ := And.intro (exists_rel P Q) (exists_rel Q R)
  simpa using rel_le (Q := R) (Sum.elim v w) (a.trans (by grw [b, Set.Sum.elim_range, Submodule.span_union]; order))

theorem rel_semi {φ : K →+* K} (f : V →ₛₗ[φ] V) (h : Q ≤ Q'.comap f) (k : ∀ R, Q' ≤ R → P ≤ R.comap f → P' ≤ R) : rel P' Q' ≤ rel P Q := by
  obtain ⟨v, a⟩ := exists_rel P Q
  simpa using rel_le (f ∘ v) (k _ le_sup_left (a.trans (sup_le (fun x m => Submodule.mem_sup_left (h m))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))))))

end

variable {I Q : Type} [Fintype I] [DecidableEq I]

def supp (K : Type) [Field K] (r : I → I → Prop) : Submodule K (Matrix I I K) where
  carrier := {X | ∀ i j, ¬r i j → X i j = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

open Classical in
def pairs (r : I → I → Prop) : ℕ := #{x : I × I | r x.1 x.2}

omit [DecidableEq I] in
theorem pairs_mono {r r' : I → I → Prop} (h : ∀ a b, r a b → r' a b) : pairs r ≤ pairs r' := card_le_card (by simpa [subset_iff])

theorem pairs_prod (A B : Finset I) : pairs (fun a b => a ∈ A ∧ b ∈ B) = #A * #B := by rw [pairs, ← card_product]; congr 1; ext; simp

omit [DecidableEq I] in
theorem rel_supp (K : Type) [Field K] (r r' : I → I → Prop) : rel (supp K r) (supp K r') = pairs fun a b => r a b ∧ ¬r' a b := by
  classical
  let f : Matrix I I K →ₗ[K] {x : I × I // r x.1 x.2 ∧ ¬r' x.1 x.2} → K := ⟨⟨fun X x => X x.1.1 x.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : (supp K r).map f = ⊤ := Submodule.eq_top_iff'.2 fun v =>
    ⟨.of fun i j => if h : r i j ∧ ¬r' i j then v ⟨(i, j), h⟩ else 0, fun i j n => by simp [n], funext fun x => dite_eq_left x.2⟩
  rw [rel_eq (P := supp K r) (Q := supp K r') f fun X m => ⟨fun h => funext fun x => h _ _ x.2.2,
    fun h i j n => (em (r i j)).elim (fun k => congr($h ⟨(i, j), k, n⟩)) (m i j)⟩, this]
  simp [pairs, Fintype.card_subtype]

structure Moves (C B J : Finset I) : Prop where
  lower : J ∩ C ⊆ B
  upper : B ⊆ J ∪ C
  card : #B = #J

namespace Moves

variable {C B J : Finset I}

theorem compl (h : Moves C B J) : Moves Cᶜ Bᶜ Jᶜ :=
  ⟨by simpa using compl_subset_compl.2 h.upper, by simpa using compl_subset_compl.2 h.lower, by simp [card_compl, h.card]⟩

omit [Fintype I] in
theorem card_le (h : Moves C B J) (P : I → Prop) [DecidablePred P] (m : ∀ a ∈ C, ∀ b ∉ C, P a → P b) :
    #{a ∈ B | P a} ≤ #{a ∈ J | P a} ∧ ∀ a ∈ B \ J, ¬P a → (∀ b ∉ C, P b) → #{a ∈ B | P a} < #{a ∈ J | P a} := by
  let e := equivOfCardEq (card_sdiff_comm h.card)
  have inn (a : ↥(B \ J)) : a.1 ∈ C := by have := a.2; have := h.upper; grind
  have out (a : ↥(J \ B)) : a.1 ∉ C := by have := a.2; have := h.lower; grind
  have le (a : ↥(B \ J)) (_ : a ∈ univ) : (if P a then 1 else 0) ≤ if P (e a) then 1 else 0 := by have := m _ (inn a) _ (out (e a)); grind
  simp only [card_filter]
  rw [← sum_inter_add_sum_sdiff B J, ← sum_inter_add_sum_sdiff J B, inter_comm, ← sum_coe_sort (B \ J), ← sum_coe_sort (J \ B), ← e.sum_comp]
  exact ⟨by grw [sum_le_sum le], fun a m n k => Nat.add_lt_add_left (sum_lt_sum le ⟨⟨a, m⟩, mem_univ _, by simp [n, k _ (out _)]⟩) _⟩

end Moves

variable [Fintype Q] {C : Finset I} {B J : Q → Finset I} {n : Q → ℤ}

theorem moves_inter (chain : ∀ s t, n s ≤ n t → B s ⊆ B t ∧ J s ⊆ J t) (h : ∀ s, Moves C (B s) (J s)) (P : Q → Prop) [DecidablePred P] :
    Moves C {a | ∀ s, P s → a ∈ B s} {a | ∀ s, P s → a ∈ J s} := by
  by_cases! ex : ∃ s, P s
  · obtain ⟨s, m, min⟩ := Set.exists_min_image {s | P s} n (Set.toFinite _) ex
    convert h s <;> ext a <;> rw [mem_filter_univ]
    exacts [⟨(· s m), fun k t p => (chain s t (min t p)).1 k⟩, ⟨(· s m), fun k t p => (chain s t (min t p)).2 k⟩]
  · constructor <;> simp [ex]

theorem pairs_le (chain : ∀ s t, n s ≤ n t → B s ⊆ B t ∧ J s ⊆ J t) (h : ∀ s, Moves C (B s) (J s)) {r : I → I → Prop} (irr : ∀ a, ¬r a a)
    (yes : ∀ a ∉ C, ∀ b ∈ C, r a b) (no : ∀ a ∈ C, ∀ b, r a b → b ∈ C) :
    pairs (fun a b => (∀ s, b ∈ B s → a ∈ B s) ∧ r a b) < pairs (fun a b => (∀ s, b ∈ J s → a ∈ J s) ∧ r a b) ∨ B = J := by
  classical
  refine or_iff_not_imp_right.2 fun ne => ?_
  have row (u : I → I → Prop) [DecidableRel u] : pairs (fun a b => u a b ∧ r a b) = ∑ a, #{b ∈ ({b | u a b} : Finset I) | r a b} := by
    simp only [pairs, filter_filter, card_filter, Fintype.sum_prod_type]
  have col (u : I → I → Prop) [DecidableRel u] : pairs (fun a b => u a b ∧ r a b) = ∑ b, #{a ∈ ({a | u a b} : Finset I) | r a b} := by
    simp only [pairs, filter_filter, card_filter, Fintype.sum_prod_type_right]
  refine lt_of_lt_of_le (b := pairs fun a b => (∀ s, b ∈ B s → a ∈ J s) ∧ r a b) ?_ ?_
  · obtain ⟨s, ne⟩ := Function.ne_iff.1 ne
    obtain ⟨b, m, k⟩ := not_subset.1 fun l => ne (eq_of_subset_of_card_le l (h s).card.ge)
    have key (b) := (moves_inter chain h (b ∈ B ·)).card_le (r · b) fun a m c k l => yes c k b (no a m b l)
    rw [col, col]
    exact sum_lt_sum (fun b _ => (key b).1) ⟨b, mem_univ _, (key b).2 b (by simpa using ⟨s, m, k⟩) (irr b)
      fun a c => yes a c b ((mem_union.1 ((h s).upper m)).resolve_left k)⟩
  · rw [row, row]
    refine sum_le_sum fun a _ => ?_
    simpa only [mem_compl, not_imp_not] using ((moves_inter (n := -n) (fun s t l => by simpa using chain t s (by simpa using l))
      (h · |>.compl) (a ∉ J ·)).card_le (r a) fun b m c k l => yes a (fun z => mem_compl.1 m (no a z b l)) c (by simpa using k)).1

end ArthurParameters.Ambient.Zip
