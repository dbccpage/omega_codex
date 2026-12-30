import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem CutNOPushA_mul {f g : F} {D E : HDiv K F} (hf : IsDivOf K F f D) (hg : IsDivOf K F g E) :
    IsDivOf K F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem CutNOPushA_inv {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) :
    IsDivOf K F f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem CutNOPushA_pow {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) (n : ℕ) :
    IsDivOf K F (f ^ n) (n • D) := fun V t ht => by
  rw [map_pow, hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem CutNOPushA_congr {f : F} {D E : HDiv K F} (hf : IsDivOf K F f D) (h : D = E) :
    IsDivOf K F f E := h ▸ hf

theorem CutNOPushA_push (s : ConstantPreservingAut₃ K F) {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) :
    IsDivOf K F (s.σ f) (HDiv.push s D) := fun W t ht => by
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

end B
end PadicSections
