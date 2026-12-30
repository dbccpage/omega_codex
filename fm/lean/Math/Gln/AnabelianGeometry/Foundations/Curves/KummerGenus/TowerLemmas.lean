import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.RootAdjunctionDegree

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem eq_of_prod_eq_pow_of_eq_one_or_eq {l : ℕ} (hl : 2 ≤ l) (d : ℕ → ℕ) :
    ∀ m, (∀ j < m, d j = 1 ∨ d j = l) → ∏ j ∈ Finset.range m, d j = l ^ m → ∀ j < m, d j = l := by
  intro m
  induction m with
  | zero => intro _ _ j hj; omega
  | succ m ih =>
    intro hd hp j hj
    rw [Finset.prod_range_succ, pow_succ] at hp
    have hle : ∏ j ∈ Finset.range m, d j ≤ l ^ m := by
      have := Finset.prod_le_pow_card (Finset.range m) d l (fun j hj => by
        rw [Finset.mem_range] at hj
        rcases hd j (by omega) with h | h <;> omega)
      simpa using this
    have hdm : d m = l := by
      rcases hd m (by omega) with h | h
      · rw [h, mul_one] at hp
        have : l ^ m < l ^ m * l := lt_mul_of_one_lt_right (by positivity) (by omega)
        omega
      · exact h
    have hP : ∏ j ∈ Finset.range m, d j = l ^ m := by
      rw [hdm] at hp; exact Nat.eq_of_mul_eq_mul_right (by omega) hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact ih (fun j hj => hd j (by omega)) hP j h
    · rw [h]; exact hdm

variable {L M : Type} [Field L] [Field M] [Algebra L M]

theorem relfinrank_chain_eq_prod (K : ℕ → IntermediateField L M) (hmono : ∀ j, K j ≤ K (j + 1)) :
    ∀ m, (K 0).relfinrank (K m) = ∏ j ∈ Finset.range m, (K j).relfinrank (K (j + 1)) := by
  have hm : Monotone K := monotone_nat_of_le_succ hmono
  intro m
  induction m with
  | zero => simp [relfinrank_self]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, relfinrank_mul_relfinrank (hm (Nat.zero_le m)) (hmono m)]

theorem relfinrank_adjoin_root_eq_one_or_prime {l : ℕ} (hl : l.Prime) (C : IntermediateField L M) {ζ : M}
    (hζ : IsPrimitiveRoot ζ l) (hζC : ζ ∈ C) {w : M} (hw : w ^ l ∈ C) :
    C.relfinrank (adjoin L ((C : Set M) ∪ {w})) = 1 ∨
      C.relfinrank (adjoin L ((C : Set M) ∪ {w})) = l := by
  have hCC' : C ≤ (adjoin C {w}).restrictScalars L := fun x hx =>
    (adjoin C {w}).algebraMap_mem ⟨x, hx⟩
  have hext : extendScalars hCC' = adjoin C {w} := restrictScalars_injective L rfl
  have hζC' : IsPrimitiveRoot (⟨ζ, hζC⟩ : C) l :=
    IsPrimitiveRoot.of_map_of_injective (f := C.val) hζ C.val.injective
  have hstep := finrank_adjoin_root_eq_one_or_prime hl hζC' (c := ⟨w ^ l, hw⟩) (z := w) rfl
  rw [← hext, ← relfinrank_eq_finrank_of_le hCC', restrictScalars_adjoin] at hstep
  exact hstep

theorem mem_of_pow_eq_pow_of_primitiveRoot_mem {l : ℕ} (hl : l.Prime) (C : IntermediateField L M) {ζ : M}
    (hζ : IsPrimitiveRoot ζ l) (hζC : ζ ∈ C) {w u : M} (hu : u ∈ C) (hw : w ^ l = u ^ l) : w ∈ C := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [zero_pow hl.ne_zero] at hw
    rw [pow_eq_zero_iff hl.ne_zero] at hw
    rw [hw]; exact C.zero_mem
  · have h1 : (w / u) ^ l = 1 := by rw [div_pow, hw, div_self (pow_ne_zero _ hu0)]
    have : NeZero l := ⟨hl.ne_zero⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    have : w = u * ζ ^ i := by rw [hi]; field_simp
    rw [this]
    exact C.mul_mem hu (pow_mem hζC i)

theorem adjoin_simple_eq_top_of_eq_adjoin_union (C E : IntermediateField L M) (hle : C ≤ E) {w : M} (hwE : w ∈ E)
    (hE : E = adjoin L ((C : Set M) ∪ {w})) :
    letI : Algebra C E := (IntermediateField.inclusion hle).toAlgebra
    adjoin C {(⟨w, hwE⟩ : E)} = ⊤ := by
  letI : Algebra C E := (IntermediateField.inclusion hle).toAlgebra
  let φ : E →ₐ[C] M := { toRingHom := E.val.toRingHom, commutes' := fun c => rfl }
  rw [eq_top_iff]
  intro x _
  have hx : (x : M) ∈ (adjoin C {w} : IntermediateField C M) := by
    have : (x : M) ∈ (adjoin C {w}).restrictScalars L := by
      rw [restrictScalars_adjoin, ← hE]; exact x.2
    exact this
  have hmap : (adjoin C {(⟨w, hwE⟩ : E)}).map φ = adjoin C {w} := by
    rw [adjoin_map, Set.image_singleton]; rfl
  rw [← hmap] at hx
  obtain ⟨x', hx', hxx⟩ := hx
  have : x' = x := Subtype.ext hxx
  rw [← this]; exact hx'

end G
end PadicSections
