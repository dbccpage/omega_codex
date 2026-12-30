import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.KernelVectorLift
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.JetSurjectivity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G

open PadicSections.B PadicSections.K.PlaceFunctionValue Matrix

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem OOpMvG_val_sum {L : Type} [Field L] [Algebra k L] (V : HPlace k L) {ι : Type}
    (S : Finset ι) (x y : ι → L) (α β : ι → k) (hx : ∀ q ∈ S, Val V (x q) (α q))
    (hy : ∀ q ∈ S, Val V (y q) (β q)) :
    Val V (∑ q ∈ S, x q * y q) (∑ q ∈ S, α q * β q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Val]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add (mul (hx a (Finset.mem_insert_self a S)) (hy a (Finset.mem_insert_self a S)))
      (ih (fun q hq => hx q (Finset.mem_insert_of_mem hq)) fun q hq => hy q (Finset.mem_insert_of_mem hq))

noncomputable def OOpMvG_ev [IsAlgClosed k] {L : Type} [Field L] [Algebra k L]
    (hL : IsFunField k L) (P : HPlace k L) : ↥P.1 →+* k where
  toFun x := PlaceValue P (x : L)
  map_one' := placeValue_one₃ P
  map_mul' x y := placeValue_mul₂ hL x.2 y.2
  map_zero' := placeValue_eq (by simp)
  map_add' x y := placeValue_eq (add (fontaineMazurCompatibleSystem₂_value hL x.2) (fontaineMazurCompatibleSystem₂_value hL y.2))

def OOpMvG_const {L : Type} [Field L] [Algebra k L] (P : HPlace k L) : k →+* ↥P.1 where
  toFun c := ⟨algebraMap k L c, P.2.1 c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem OOpMvG_unit [IsAlgClosed k] {L : Type} [Field L] [Algebra k L] (hL : IsFunField k L)
    (P : HPlace k L) (x : ↥P.1) (hx : OOpMvG_ev hL P x ≠ 0) : IsUnit x := by
  have hx' : PlaceValue P (x : L) ≠ 0 := hx
  have hinv := inv_mem_of_placeValue_ne_zero hL x.2 hx'
  have hx0 : (x : L) ≠ 0 := by
    intro h; apply hx'; rw [h]; exact placeValue_eq (by simp)
  exact IsUnit.of_mul_eq_one (b := (⟨(x : L)⁻¹, hinv⟩ : ↥P.1)) (Subtype.ext (mul_inv_cancel₀ hx0))

end G
end PadicSections
