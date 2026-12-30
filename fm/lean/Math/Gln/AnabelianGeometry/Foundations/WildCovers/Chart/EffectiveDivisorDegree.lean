import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace Y

open PadicSections.B

theorem sum_toNat_support_eq_deg_of_effective {k Fb : Type} [Field k] [IsAlgClosed k] [Field Fb] [Algebra k Fb]
    (hF : IsFunField k Fb) (Kω : HDiv k Fb) (hK : ∀ W, 0 ≤ Kω W) :
    (∑ W ∈ Kω.support, ((Kω W).toNat : ℤ)) = HDiv.deg Kω := by
  have hdeg := (V.CBaseT_base k Fb hF).2.2.2.2.2.1
  unfold HDiv.deg
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [hdeg W, Int.toNat_of_nonneg (hK W)]
  push_cast
  ring

theorem genus_nonneg_of_isAlgClosed₃ {k Fb : Type} [Field k] [IsAlgClosed k] [Field Fb]
    [Algebra k Fb] (hF : IsFunField k Fb) {g : ℤ} (hg : IsGenus k Fb g) : 0 ≤ g := by
  have h1 := (V.CBaseT_base k Fb hF).2.2.2.1
  obtain ⟨-, h2⟩ := hg.1 0
  have h0 : HDiv.deg (0 : HDiv k Fb) = 0 := by
    unfold HDiv.deg; exact Finsupp.sum_zero_index
  rw [h0, h1] at h2
  push_cast at h2
  linarith

end Y
end PadicSections
