import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem kummer_exponent_unique {F A : Type} [Field F] [Field A] [Algebra F A] (n : ℕ) (hn : 1 ≤ n)
    (ζ : F) (hζ : IsPrimitiveRoot ζ n) (y : A ≃ₐ[F] A) (u v : A) (hv0 : v ≠ 0)
    (huv : u ^ n = v ^ n) (j k : ZMod n) (hv : y v = algebraMap F A ζ ^ j.val * v)
    (hu : y u = algebraMap F A ζ ^ k.val * u) : k = j := by
  have : NeZero n := ⟨by omega⟩
  have hζA : IsPrimitiveRoot (algebraMap F A ζ) n :=
    hζ.map_of_injective (algebraMap F A).injective
  have hu0 : u ≠ 0 := by
    intro h; apply hv0; rw [h, zero_pow (by omega)] at huv
    exact pow_eq_zero_iff (by omega) |>.1 huv.symm
  set ε := u / v with hε
  have hεn : ε ^ n = 1 := by rw [hε, div_pow, huv, div_self (pow_ne_zero _ hv0)]
  obtain ⟨i, -, hi⟩ := hζA.eq_pow_of_pow_eq_one hεn
  have hyε : y ε = ε := by rw [← hi, map_pow, AlgEquiv.commutes]
  have huε : u = ε * v := by rw [hε, div_mul_cancel₀ _ hv0]
  have h1 : algebraMap F A ζ ^ k.val * u = algebraMap F A ζ ^ j.val * u := by
    rw [← hu]
    conv_lhs => rw [huε]
    rw [map_mul, hyε, hv, huε]; ring
  have h2 := mul_right_cancel₀ hu0 h1
  exact ZMod.val_injective n (hζA.pow_inj (ZMod.val_lt k) (ZMod.val_lt j) h2)
