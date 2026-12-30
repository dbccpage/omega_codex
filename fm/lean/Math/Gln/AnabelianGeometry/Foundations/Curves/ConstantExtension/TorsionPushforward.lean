import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ConormSingle

namespace PadicSections
namespace G
namespace PicTorsionPushInverse

open B V

theorem P_pow {k F : Type} [Field k] [Field F] [Algebra k F] (hdeg : ∀ V : HPlace k F, V.deg = 1)
    {f : F} {X : HDiv k F} (hf : ∀ V ∈ X.support, V.1.valuation f = 1) (m : ℕ) :
    ValueProdOnDivisor (f ^ m) X = ValueProdOnDivisor f X ^ m := by
  induction m with
  | zero =>
    have := ConstantDivisorValues.P_const (k := k) (F := F) one_ne_zero X
    simpa using this
  | succ m ih =>
    rw [pow_succ, ConstantDivisorValues.P_mul hdeg (fun V hV => by rw [map_pow, hf V hV, one_pow]) hf, ih,
      pow_succ]

theorem div_const {k F : Type} [Field k] [Field F] [Algebra k F] {c : k} (hc : c ≠ 0) :
    IsDivOf k F (algebraMap k F c) 0 := fun V t _ => by
  rw [place_valuation_nonzero_const V hc]; simp

theorem hDiv_push_push_inv {K F : Type} [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F)
    (D : HDiv K F) : HDiv.push s (HDiv.push s.inv D) = D := by
  unfold HDiv.push
  simp only [Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have : (HPlace.push s ∘ HPlace.push s.inv) = id := funext fun V => HPlace.push_inv s V
  rw [this, Finsupp.mapDomain_id]

theorem pic0_push_mk {K F : Type} [Field K] [Field F] [Algebra K F] (hd : PlaceDegreeAutInvariant.{0})
    (s : ConstantPreservingAut₃ K F) (D : DegreeZeroDivisors K F) :
    PicardZero.push hd s (QuotientAddGroup.mk D) = QuotientAddGroup.mk (DegreeZeroDivisors.push hd s D) := rfl

theorem tors_push_inv {K F : Type} [Field K] [Field F] [Algebra K F] (hd : PlaceDegreeAutInvariant.{0})
    (s : ConstantPreservingAut₃ K F) (n : ℕ) (x : Pic0Tors K F n) :
    Pic0Tors.push hd s n (Pic0Tors.push hd s.inv n x) = x := by
  apply Subtype.ext
  change PicardZero.push hd s (PicardZero.push hd s.inv (x : PicardZero K F)) = x
  induction (x : PicardZero K F) using QuotientAddGroup.induction_on with
  | H D =>
    rw [pic0_push_mk, pic0_push_mk]
    congr 1
    apply Subtype.ext
    exact hDiv_push_push_inv s (D : HDiv K F)

end PicTorsionPushInverse
end G
end PadicSections
