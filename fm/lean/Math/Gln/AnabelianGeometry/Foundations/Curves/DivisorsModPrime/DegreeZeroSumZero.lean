import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsModPrime.Reduction

namespace PadicSections
namespace G
open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_eq_sum_of_place_deg_one₂ (hd : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    HDiv.deg D = D.sum fun _ n => n := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun V _ => by simp [hd V]

theorem sum_divisorReductionMod_eq_cast (l : ℕ) (D : HDiv k F) :
    Finsupp.liftAddHom (fun _ => AddMonoidHom.id (ZMod l)) (DivisorReductionMod k F l D) =
      ((D.sum fun _ n => n : ℤ) : ZMod l) := by
  rw [Finsupp.liftAddHom_apply, DivisorReductionMod, Finsupp.sum_mapRange_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem divisorReductionMod_mem_sumZeroFinsupp (l : ℕ) (hd : ∀ V : HPlace k F, V.deg = 1) {D : HDiv k F}
    (h0 : HDiv.deg D = 0) : DivisorReductionMod k F l D ∈ SumZeroFinsupp (HPlace k F) (ZMod l) := by
  show Finsupp.liftAddHom (fun _ => AddMonoidHom.id (ZMod l)) (DivisorReductionMod k F l D) = 0
  rw [sum_divisorReductionMod_eq_cast, ← deg_eq_sum_of_place_deg_one₂ hd, h0, Int.cast_zero]

end G
end PadicSections
