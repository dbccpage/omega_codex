import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_pow₂ {a : F} {A : HDiv k F} (hA : IsDivOf k F a A) (n : ℕ) :
    IsDivOf k F (a ^ n) ((n : ℤ) • A) := by
  intro V t ht
  rw [map_pow, hA V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem isDivOf_inv₂ {a : F} {A : HDiv k F} (hA : IsDivOf k F a A) :
    IsDivOf k F a⁻¹ (-A) := by
  intro V t ht
  rw [map_inv₀, hA V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_mul₂ {a b : F} {A B : HDiv k F} (hA : IsDivOf k F a A) (hB : IsDivOf k F b B) :
    IsDivOf k F (a * b) (A + B) := by
  intro V t ht
  rw [map_mul, hA V t ht, hB V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem formIn_sub_smul {c : F} {D E : HDiv k F} {η : KaehlerDifferential k F}
    (hc : IsDivOf k F c D) (hη : FormIn E η) : FormIn (E - D) (c • η) := by
  intro V t ht
  obtain ⟨h, rfl, hh⟩ := hη V t ht
  refine ⟨c * h, by rw [smul_smul], ?_⟩
  rw [map_mul, hc V t ht, Finsupp.sub_apply, neg_sub, sub_eq_add_neg,
    zpow_add₀ (Voc_unif_ne_zero V ht)]
  gcongr

end G
end PadicSections

end
