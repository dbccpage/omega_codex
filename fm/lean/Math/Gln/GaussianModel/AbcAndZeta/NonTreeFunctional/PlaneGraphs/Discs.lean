import Gln.ForMathlib.Combinatorics.SurfaceMap.Basic

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E V H Λ A : Type} [Fintype V] {e q j γ : ℕ}

theorem nodup_legDarts : (legDarts A q).Nodup := List.nodup_ofFn.2 fun _ => by simp

abbrev Closes (M : V → List (Dart E)) (o : Multiset (Dart E)) : Prop :=
  excess Dart.flip (dartsOf M) = excess Dart.flip o

theorem Closes.unpaired_iff [Fintype Λ] {M : V → List (Dart (Λ ⊕ A))}
    (closes : Closes M (univ.1.map (.inl ·, false))) (once : (dartsOf M).Nodup) (d : Dart (Λ ⊕ A)) :
    (∃ v, d ∈ M v) ∧ (¬∃ v, d.flip ∈ M v) ↔ d.1.isLeft ∧ d.2 = false := by
  have legs := congr(d ∈ $(eq_filter_of_excess_eq Dart.flip_flip once closes (by simp [Dart.flip])))
  obtain ⟨_ | _, _ | _⟩ := d <;> simpa [Multiset.mem_sum] using legs.symm

section
variable {M : V → List (Dart E)} {out : List (Dart E)}

theorem IsPlanar.isDisc {M : V → List (Dart (Fin q ⊕ A))} (planar : IsPlanar M (legDarts A q))
    (nodup : (dartsOf M).Nodup) : IsDisc M (legDarts A q) := by
  have closes : Closes M (univ.1.map (.inl ·, false)) := Fin.univ_val_map _ ▸ planar.excess_eq
  refine ⟨⟨nodup, nodup_legDarts, fun d => ?_⟩, planar⟩
  rw [closes.unpaired_iff nodup]
  obtain ⟨_ | _, _ | _⟩ := d <;> simp [legDarts]

variable (map : IsCombinatorialMap M out)
include map

theorem IsCombinatorialMap.coe_eq : .ofList out = (dartsOf M).filter (·.flip ∉ dartsOf M) :=
  ((Multiset.coe_nodup.2 map.nodup).ext (map.nodup_darts.filter _)).2 fun d => by
    simp [map.mem_out, Multiset.mem_sum]

theorem IsCombinatorialMap.closes : Closes M out := by
  rw [Closes, map.coe_eq, excess_filter Dart.flip_flip map.nodup_darts]

theorem IsCombinatorialMap.length_le : out.length ≤ ∑ v, (M v).length := by
  simpa using Multiset.card_le_card (map.coe_eq.trans_le (Multiset.filter_le ..))

theorem IsCombinatorialMap.nodup_dartsOf_add_map_flip :
    (dartsOf M + (Multiset.ofList out).map Dart.flip).Nodup := by
  rw [Multiset.nodup_add, Multiset.disjoint_right]
  refine ⟨map.nodup_darts, map.nodup.map (Function.Involutive.injective Dart.flip_flip), ?_⟩
  simpa [Multiset.mem_sum, -Prod.forall, -Prod.exists] using fun d leg => ((map.mem_out d).1 leg).2

end

theorem IsCombinatorialMap.injective_boundary_dart_edge {M : V → List (Dart E)} {port : Fin q → Dart E}
    (map : IsCombinatorialMap M (.ofFn port)) :
    Function.Injective fun i => (port i).1 := by
  have leg (i) := (map.mem_out _).1 (List.mem_ofFn.2 ⟨i, rfl⟩)
  refine fun i j eq => List.nodup_ofFn.1 map.nodup (Prod.ext eq (by_contra fun other => ?_))
  exact (leg i).2 (Prod.ext (x := (port i).flip) eq (Bool.not_eq_iff.2 other) ▸ (leg j).1)

def FormsMaps [Fintype Λ] (M : H → List (Dart (Λ ⊕ A))) (γ : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (u : V → H), Closes (M ∘ u) (univ.1.map (.inl ·, false)) →
    (dartsOf (M ∘ u)).Nodup ∧ GenusLE (M ∘ u) γ

theorem FormsMaps.comp [Fintype Λ] {M : H → List (Dart (Λ ⊕ A))}
    (h : FormsMaps M γ) {H' : Type} {M'}
    (g : H' → H) (eq : ∀ h, M' h = M (g h)) : FormsMaps M' γ :=
  funext eq ▸ fun V _ u => h V (g ∘ u)

def ClosesInside (M : V → List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  (∀ a b, excess Dart.flip (dartsOf M) (.inr a, b) = 0) ∧
    excess Dart.flip (dartsOf M) (.inl 0, false) = 1

theorem ClosesInside.count_inr [DecidableEq A] {M : V → List (Dart (Fin (e + 1) ⊕ A))}
    (h : ClosesInside M) (a b) : (dartsOf M).count (.inr a, !b) = (dartsOf M).count (.inr a, b) :=
  excess_flip_eq_zero.1 (h.1 a b)

theorem ClosesInside.count_inl [DecidableEq A] {M : V → List (Dart (Fin (e + 1) ⊕ A))}
    (h : ClosesInside M) :
    (dartsOf M).count (.inl 0, false) = (dartsOf M).count (.inl 0, true) + 1 := by
  exact_mod_cast eq_add_of_sub_eq' ((excess_flip ..).symm.trans h.2)

theorem Closes.closesInside {M : V → List (Dart (Fin (e + 1) ⊕ A))}
    (h : Closes M (univ.1.map (.inl ·, false))) : ClosesInside M := by
  rw [ClosesInside, h]
  simp [excess_flip, Dart.flip, Multiset.count_map, Multiset.filter_eq, -Fin.univ_val_map]

structure FormsDiscs (M : H → List (Dart (Fin (e + 1) ⊕ A))) : Prop where
  rooted : IsRooted M
  disc (V : Type) [Fintype V] (u : V → H) :
    ClosesInside (M ∘ u) → IsDisc (M ∘ u) (legDarts A (e + 1))

theorem IsRooted.ne_nil {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : IsRooted M) (v) :
    M v ≠ [] := by
  obtain ⟨_, rfl, d, mem, -⟩ := h {v} ⟨v, rfl⟩
  exact List.ne_nil_of_mem mem

section
variable {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M)
include h

theorem FormsDiscs.comp {H' : Type} {M'} (g : H' → H) (eq : ∀ h, M' h = M (g h)) :
    FormsDiscs M' := by
  obtain rfl := funext eq
  exact ⟨fun S ne => by simpa using h.rooted _ (ne.image g), fun V _ u => h.disc V (g ∘ u)⟩

theorem FormsDiscs.formsMaps : FormsMaps M 0 := fun V _ u closes =>
  have disc := h.disc V u closes.closesInside
  ⟨disc.nodup_darts, disc.genusLE⟩

end

theorem formsDiscs_legDarts : FormsDiscs fun _ : Unit => legDarts Empty (e + 1) where
  rooted _ := fun ⟨v, hv⟩ =>
    ⟨v, hv, (.inl 0, false), by simp [legDarts], by simp, by simp [legDarts, Dart.flip]⟩
  disc V _ u closes := by
    have darts : dartsOf ((fun _ => legDarts Empty (e + 1)) ∘ u) =
        card V • (legDarts Empty (e + 1) : Multiset _) := by
      simp only [dartsOf, Function.comp, sum_const, card_univ]
    have one : card V = 1 := by
      have once := closes.2
      rw [darts, map_nsmul, Pi.smul_apply, nsmul_eq_mul] at once
      exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) once
    have planar : IsPlanar ((fun _ => legDarts Empty (e + 1)) ∘ u) (legDarts Empty (e + 1)) :=
      fun _ _ _ => by simp [one]
    exact planar.isDisc (by simpa [darts, one] using nodup_legDarts)

end PlaneNet
