import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem twOverSet_mono {S S' : Set (HPlace k L)} (hSS : S ⊆ S') {E : Type} [Field E]
    [Algebra L E] (W : ValuationSubring E) (h : twOverSet k L S E W) : twOverSet k L S' E W := by
  obtain ⟨V, hV, h⟩ := h
  exact ⟨V, hSS hV, h⟩

theorem twT_mono₃ (l : ℕ) {S S' : Set (HPlace k L)} (hSS : S ⊆ S') :
    twT k L A l S ≤ twT k L A l S' := by
  unfold twT
  refine iSup_le fun E => ?_
  exact le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, fun W hW hk hno =>
    E.2.2.2.2 W hW hk (fun h => hno (twOverSet_mono hSS W h))⟩ le_rfl

section psi

variable {T : Type} [Field T] [Algebra L T]

def InducedBaseRingAut (e : T ≃+* T)
    (he1 : ∀ a : L, ∃ a' : L, e (algebraMap L T a) = algebraMap L T a')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T a) = algebraMap L T a') : L ≃+* L where
  toFun a := Classical.choose (he1 a)
  invFun a := Classical.choose (he2 a)
  left_inv a := by
    apply (algebraMap L T).injective
    show algebraMap L T (Classical.choose (he2 (Classical.choose (he1 a)))) = _
    rw [← Classical.choose_spec (he2 _), ← Classical.choose_spec (he1 a),
      RingEquiv.symm_apply_apply]
  right_inv a := by
    apply (algebraMap L T).injective
    show algebraMap L T (Classical.choose (he1 (Classical.choose (he2 a)))) = _
    rw [← Classical.choose_spec (he1 _), ← Classical.choose_spec (he2 a),
      RingEquiv.apply_symm_apply]
  map_mul' a b := by
    apply (algebraMap L T).injective
    rw [← Classical.choose_spec (he1 _), map_mul, map_mul, map_mul]
    exact congrArg₂ (· * ·) (Classical.choose_spec (he1 a)) (Classical.choose_spec (he1 b))
  map_add' a b := by
    apply (algebraMap L T).injective
    rw [← Classical.choose_spec (he1 _), map_add, map_add, map_add]
    exact congrArg₂ (· + ·) (Classical.choose_spec (he1 a)) (Classical.choose_spec (he1 b))

theorem inducedBaseRingAut_spec (e : T ≃+* T)
    (he1 : ∀ a : L, ∃ a' : L, e (algebraMap L T a) = algebraMap L T a')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T a) = algebraMap L T a') (a : L) :
    e (algebraMap L T a) = algebraMap L T (InducedBaseRingAut e he1 he2 a) :=
  Classical.choose_spec (he1 a)

end psi

end G
end PadicSections
