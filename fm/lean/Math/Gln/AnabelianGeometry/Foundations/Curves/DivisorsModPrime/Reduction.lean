import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.SupportBijection

namespace PadicSections
namespace G
open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisorReductionMod_add (l : ℕ) (D E : HDiv k F) :
    DivisorReductionMod k F l (D + E) = DivisorReductionMod k F l D + DivisorReductionMod k F l E := by
  ext V; simp [DivisorReductionMod]

theorem divisorReductionMod_nsmul (l n : ℕ) (D : HDiv k F) :
    DivisorReductionMod k F l (n • D) = n • DivisorReductionMod k F l D := by
  ext V; simp [DivisorReductionMod]

theorem divisorReductionMod_sub (l : ℕ) (D E : HDiv k F) :
    DivisorReductionMod k F l (D - E) = DivisorReductionMod k F l D - DivisorReductionMod k F l E := by
  ext V; simp [DivisorReductionMod]

theorem divisorReductionMod_eq_zero_iff (l : ℕ) (D : HDiv k F) :
    DivisorReductionMod k F l D = 0 ↔ ∃ E : HDiv k F, D = (l : ℤ) • E := by
  constructor
  · intro h
    have hd : ∀ V, (l : ℤ) ∣ D V := fun V => by
      have := congrArg (fun w => w V) h
      simpa [DivisorReductionMod, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
    refine ⟨Finsupp.mapRange (fun n : ℤ => n / (l : ℤ)) (by simp) D, ?_⟩
    ext V
    simp [Int.mul_ediv_cancel' (hd V)]
  · rintro ⟨E, rfl⟩
    ext V; simp [DivisorReductionMod]

end G
end PadicSections
