import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimePowerComposita

namespace PadicSections
namespace G

open IntermediateField in
theorem finrank_adjoin_root_eq_one_or_prime {F L : Type} [Field F] [Field L] [Algebra F L] {l : ℕ} (hl : l.Prime)
    {ζ : F} (hζ : IsPrimitiveRoot ζ l) {c : F} {z : L} (hz : z ^ l = algebraMap F L c) :
    Module.finrank F F⟮z⟯ = 1 ∨ Module.finrank F F⟮z⟯ = l := by
  have hmon : (Polynomial.X ^ l - Polynomial.C c).Monic := Polynomial.monic_X_pow_sub_C c hl.ne_zero
  have hint : IsIntegral F z := ⟨Polynomial.X ^ l - Polynomial.C c, hmon, by simp [hz]⟩
  by_cases h : ∃ w : F, w ^ l = c
  · left
    rw [IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot]
    obtain ⟨w, rfl⟩ := h
    by_cases hw : w = 0
    · subst hw
      refine ⟨0, ?_⟩
      rw [zero_pow hl.ne_zero, map_zero] at hz
      rw [map_zero, (pow_eq_zero_iff hl.ne_zero).1 hz]
    · have hwL : algebraMap F L w ≠ 0 := (map_ne_zero _).2 hw
      have h1 : (z / algebraMap F L w) ^ l = 1 := by
        rw [div_pow, hz, map_pow, div_self (pow_ne_zero _ hwL)]
      have hζL : IsPrimitiveRoot (algebraMap F L ζ) l :=
        hζ.map_of_injective (algebraMap F L).injective
      have : NeZero l := ⟨hl.ne_zero⟩
      obtain ⟨i, -, hi⟩ := hζL.eq_pow_of_pow_eq_one h1
      refine ⟨w * ζ ^ i, ?_⟩
      rw [map_mul, map_pow, hi]
      field_simp
  · right
    push_neg at h
    have hirr := X_pow_sub_C_irreducible_of_prime hl h
    have hmin : minpoly F z = Polynomial.X ^ l - Polynomial.C c :=
      (minpoly.eq_of_irreducible_of_monic hirr (by simp [hz]) hmon).symm
    rw [adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

open IntermediateField in
theorem relfinrank_adjoin_roots_eq_prime_pow {B L : Type} [Field B] [Field L] [Algebra B L] {l : ℕ} (hl : l.Prime)
    (A : IntermediateField B L) {ζ : L} (hζ : IsPrimitiveRoot ζ l) (hζA : ζ ∈ A)
    (S : Finset L) (hS : ∀ w ∈ S, w ^ l ∈ A) :
    ∃ k, A.relfinrank (adjoin B ((A : Set L) ∪ (S : Set L))) = l ^ k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [adjoin_self, relfinrank_self]⟩
  | insert w S hw ih =>
    obtain ⟨k, hk⟩ := ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))
    set C := adjoin B ((A : Set L) ∪ (S : Set L)) with hCdef
    have hAC : A ≤ C := fun x hx => subset_adjoin B _ (Or.inl hx)
    have hC' : adjoin B ((A : Set L) ∪ ((insert w S : Finset L) : Set L)) =
        (adjoin C {w}).restrictScalars B := by
      rw [hCdef, adjoin_adjoin_left]
      congr 1
      ext x
      simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hCC' : C ≤ (adjoin C {w}).restrictScalars B := fun x hx =>
      (adjoin C {w}).algebraMap_mem ⟨x, hx⟩
    have hext : extendScalars hCC' = adjoin C {w} := restrictScalars_injective B rfl
    have hζC : IsPrimitiveRoot (⟨ζ, hAC hζA⟩ : C) l :=
      IsPrimitiveRoot.of_map_of_injective (f := C.val) hζ C.val.injective
    have hstep := finrank_adjoin_root_eq_one_or_prime hl hζC
      (c := ⟨w ^ l, hAC (hS w (Finset.mem_insert_self w S))⟩) (z := w) rfl
    rw [← hext, ← relfinrank_eq_finrank_of_le hCC'] at hstep
    rw [hC', ← relfinrank_mul_relfinrank hAC hCC', hk]
    rcases hstep with h | h <;> rw [h]
    · exact ⟨k, mul_one _⟩
    · exact ⟨k + 1, (pow_succ _ _).symm⟩

end G
end PadicSections
