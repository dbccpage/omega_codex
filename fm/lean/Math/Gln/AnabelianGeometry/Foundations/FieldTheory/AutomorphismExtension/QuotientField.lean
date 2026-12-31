import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.SumsOfProducts

noncomputable section

namespace PadicSections
namespace G

variable {A T Ω : Type} [CommRing A] [CommRing T] [Field Ω]

def PairListQuotientField (iA : A →+* Ω) (iT : T →+* Ω) : Subfield Ω where
  carrier := {x | ∃ l m : List (A × T), PairListValue iA iT m ≠ 0 ∧
    x = PairListValue iA iT l / PairListValue iA iT m}
  mul_mem' := by
    rintro _ _ ⟨l, m, hm, rfl⟩ ⟨l', m', hm', rfl⟩
    exact ⟨PairListMul l l', PairListMul m m', by rw [pairListValue_mul]; exact mul_ne_zero hm hm',
      by rw [pairListValue_mul, pairListValue_mul, div_mul_div_comm]⟩
  one_mem' := ⟨[(1, 1)], [(1, 1)], by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨l, m, hm, rfl⟩ ⟨l', m', hm', rfl⟩
    refine ⟨PairListMul l m' ++ PairListMul l' m, PairListMul m m',
      by rw [pairListValue_mul]; exact mul_ne_zero hm hm', ?_⟩
    rw [pairListValue_append, pairListValue_mul, pairListValue_mul, pairListValue_mul, div_add_div _ _ hm hm']
    ring
  zero_mem' := ⟨[], [(1, 1)], by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨l, m, hm, rfl⟩
    exact ⟨PairListNeg l, m, hm, by rw [pairListValue_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨l, m, hm, rfl⟩
    by_cases hl : PairListValue iA iT l = 0
    · exact ⟨[], [(1, 1)], by simp, by simp [hl]⟩
    · exact ⟨m, l, hl, by rw [inv_div]⟩

variable (iA : A →+* Ω) (iT : T →+* Ω)

theorem pairListQuotientField_mem_iff (x : Ω) : x ∈ PairListQuotientField iA iT ↔ ∃ l m : List (A × T),
    PairListValue iA iT m ≠ 0 ∧ x = PairListValue iA iT l / PairListValue iA iT m := Iff.rfl

theorem pairListQuotientField_ev (l : List (A × T)) : PairListValue iA iT l ∈ PairListQuotientField iA iT :=
  ⟨l, [(1, 1)], by simp, by simp⟩

theorem pairListQuotientField_A (a : A) : iA a ∈ PairListQuotientField iA iT := by
  have := pairListQuotientField_ev iA iT [(a, 1)]
  simpa using this

theorem pairListQuotientField_T (t : T) : iT t ∈ PairListQuotientField iA iT := by
  have := pairListQuotientField_ev iA iT [(1, t)]
  simpa using this

variable {iA iT} {jA : A →+* Ω} {jT : T →+* Ω}

theorem pairListQuotientField_wd (hK : ∀ l, PairListValue iA iT l = 0 ↔ PairListValue jA jT l = 0)
    {l m l' m' : List (A × T)} (hm : PairListValue iA iT m ≠ 0) (hm' : PairListValue iA iT m' ≠ 0)
    (he : PairListValue iA iT l / PairListValue iA iT m = PairListValue iA iT l' / PairListValue iA iT m') :
    PairListValue jA jT l / PairListValue jA jT m = PairListValue jA jT l' / PairListValue jA jT m' := by
  rw [div_eq_div_iff hm hm'] at he
  have h0 : PairListValue iA iT (PairListMul l m' ++ PairListNeg (PairListMul l' m)) = 0 := by
    rw [pairListValue_append, pairListValue_neg, pairListValue_mul, pairListValue_mul, he]; ring
  have h1 := (hK _).1 h0
  rw [pairListValue_append, pairListValue_neg, pairListValue_mul, pairListValue_mul] at h1
  have jm : PairListValue jA jT m ≠ 0 := fun h => hm ((hK m).2 h)
  have jm' : PairListValue jA jT m' ≠ 0 := fun h => hm' ((hK m').2 h)
  rw [div_eq_div_iff jm jm']
  linear_combination h1

end G
end PadicSections
