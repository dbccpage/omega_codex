import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.QuotientField

noncomputable section

namespace PadicSections
namespace G

variable {A T Ω : Type} [CommRing A] [CommRing T] [Field Ω]
variable {iA jA : A →+* Ω} {iT jT : T →+* Ω}

def PairListQuotientMap (iA jA : A →+* Ω) (iT jT : T →+* Ω) (x : PairListQuotientField iA iT) : Ω :=
  PairListValue jA jT (Classical.choose x.2) /
    PairListValue jA jT (Classical.choose (Classical.choose_spec x.2))

theorem pairListQuotientMap_spec (hK : ∀ l, PairListValue iA iT l = 0 ↔ PairListValue jA jT l = 0)
    (x : PairListQuotientField iA iT) (l m : List (A × T)) (hm : PairListValue iA iT m ≠ 0)
    (hx : (x : Ω) = PairListValue iA iT l / PairListValue iA iT m) :
    PairListQuotientMap iA jA iT jT x = PairListValue jA jT l / PairListValue jA jT m := by
  have hs := Classical.choose_spec (Classical.choose_spec x.2)
  exact pairListQuotientField_wd hK hs.1 hm (hs.2.symm.trans hx)

theorem pairListQuotientMap_mem (hK : ∀ l, PairListValue iA iT l = 0 ↔ PairListValue jA jT l = 0)
    (x : PairListQuotientField iA iT) : PairListQuotientMap iA jA iT jT x ∈ PairListQuotientField jA jT := by
  have hs := Classical.choose_spec (Classical.choose_spec x.2)
  exact ⟨_, _, fun h => hs.1 ((hK _).2 h), rfl⟩

theorem pairListQuotientMap_rep (x : PairListQuotientField iA iT) : ∃ l m : List (A × T),
    PairListValue iA iT m ≠ 0 ∧ (x : Ω) = PairListValue iA iT l / PairListValue iA iT m := x.2

def PairListQuotientEquiv (hK : ∀ l, PairListValue iA iT l = 0 ↔ PairListValue jA jT l = 0) :
    PairListQuotientField iA iT ≃+* PairListQuotientField jA jT where
  toFun x := ⟨PairListQuotientMap iA jA iT jT x, pairListQuotientMap_mem hK x⟩
  invFun y := ⟨PairListQuotientMap jA iA jT iT y, pairListQuotientMap_mem (fun l => (hK l).symm) y⟩
  left_inv x := by
    obtain ⟨l, m, hm, hx⟩ := pairListQuotientMap_rep x
    have jm : PairListValue jA jT m ≠ 0 := fun h => hm ((hK m).2 h)
    apply Subtype.ext
    change PairListQuotientMap jA iA jT iT ⟨PairListQuotientMap iA jA iT jT x, _⟩ = x
    rw [pairListQuotientMap_spec (fun l => (hK l).symm) _ l m jm (pairListQuotientMap_spec hK x l m hm hx), hx]
  right_inv y := by
    obtain ⟨l, m, hm, hy⟩ := pairListQuotientMap_rep y
    have jm : PairListValue iA iT m ≠ 0 := fun h => hm ((hK m).1 h)
    apply Subtype.ext
    change PairListQuotientMap iA jA iT jT ⟨PairListQuotientMap jA iA jT iT y, _⟩ = y
    rw [pairListQuotientMap_spec hK _ l m jm (pairListQuotientMap_spec (fun l => (hK l).symm) y l m hm hy), hy]
  map_mul' x y := by
    obtain ⟨l, m, hm, hx⟩ := pairListQuotientMap_rep x
    obtain ⟨l', m', hm', hy⟩ := pairListQuotientMap_rep y
    apply Subtype.ext
    change PairListQuotientMap iA jA iT jT (x * y) = PairListQuotientMap iA jA iT jT x * PairListQuotientMap iA jA iT jT y
    have hmm : PairListValue iA iT (PairListMul m m') ≠ 0 := by
      rw [pairListValue_mul]; exact mul_ne_zero hm hm'
    rw [pairListQuotientMap_spec hK x l m hm hx, pairListQuotientMap_spec hK y l' m' hm' hy,
      pairListQuotientMap_spec hK (x * y) (PairListMul l l') (PairListMul m m') hmm
        (by rw [Subfield.coe_mul, hx, hy, pairListValue_mul, pairListValue_mul, div_mul_div_comm]),
      pairListValue_mul, pairListValue_mul, div_mul_div_comm]
  map_add' x y := by
    obtain ⟨l, m, hm, hx⟩ := pairListQuotientMap_rep x
    obtain ⟨l', m', hm', hy⟩ := pairListQuotientMap_rep y
    have jm : PairListValue jA jT m ≠ 0 := fun h => hm ((hK m).2 h)
    have jm' : PairListValue jA jT m' ≠ 0 := fun h => hm' ((hK m').2 h)
    apply Subtype.ext
    change PairListQuotientMap iA jA iT jT (x + y) = PairListQuotientMap iA jA iT jT x + PairListQuotientMap iA jA iT jT y
    have hmm : PairListValue iA iT (PairListMul m m') ≠ 0 := by
      rw [pairListValue_mul]; exact mul_ne_zero hm hm'
    rw [pairListQuotientMap_spec hK x l m hm hx, pairListQuotientMap_spec hK y l' m' hm' hy,
      pairListQuotientMap_spec hK (x + y) (PairListMul l m' ++ PairListMul l' m) (PairListMul m m') hmm
        (by rw [Subfield.coe_add, hx, hy, pairListValue_append, pairListValue_mul, pairListValue_mul,
          pairListValue_mul, div_add_div _ _ hm hm']; ring),
      pairListValue_append, pairListValue_mul, pairListValue_mul, pairListValue_mul, div_add_div _ _ jm jm']
    ring

theorem pairListQuotientEquiv_ev (hK : ∀ l, PairListValue iA iT l = 0 ↔ PairListValue jA jT l = 0)
    (l : List (A × T)) :
    ((PairListQuotientEquiv hK ⟨_, pairListQuotientField_ev iA iT l⟩ : PairListQuotientField jA jT) : Ω) = PairListValue jA jT l := by
  change PairListQuotientMap iA jA iT jT _ = _
  rw [pairListQuotientMap_spec hK _ l [(1, 1)] (by simp) (by simp)]
  simp

theorem pairListQuotientEquiv_A (hK : ∀ l, PairListValue iA iT l = 0 ↔ PairListValue jA jT l = 0) (a : A) :
    ((PairListQuotientEquiv hK ⟨_, pairListQuotientField_A iA iT a⟩ : PairListQuotientField jA jT) : Ω) = jA a := by
  have := pairListQuotientEquiv_ev hK [(a, 1)]
  simp only [pairListValue_single, map_one, mul_one] at this
  convert this using 3

theorem pairListQuotientEquiv_T (hK : ∀ l, PairListValue iA iT l = 0 ↔ PairListValue jA jT l = 0) (t : T) :
    ((PairListQuotientEquiv hK ⟨_, pairListQuotientField_T iA iT t⟩ : PairListQuotientField jA jT) : Ω) = jT t := by
  have := pairListQuotientEquiv_ev hK [(1, t)]
  simp only [pairListValue_single, map_one, one_mul] at this
  convert this using 3

end G
end PadicSections
