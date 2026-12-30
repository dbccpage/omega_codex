import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace KummerValueOnTorsion

open B V K UnramifiedGaloisCover

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_mul {f g : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (hg : IsDivOf k F g E) :
    IsDivOf k F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) : IsDivOf k F f⁻¹ (-D) :=
  fun V t ht => by rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) (n : ℕ) :
    IsDivOf k F (f ^ n) (n • D) := fun V t ht => by
  rw [map_pow, hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem isDivOf_congr {f : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (h : D = E) :
    IsDivOf k F f E := h ▸ hf

theorem pow_mod_of {M : Type} [Monoid M] {z : M} {n : ℕ} (h : z ^ n = 1) (m : ℕ) :
    z ^ (m % n) = z ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, h, one_pow, mul_one]

variable {Om : Type} [Field Om] [Algebra F Om]

theorem root_const [IsAlgClosed k] {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    {s : Om} {c : k} (hs : s ^ n = algebraMap F Om (algebraMap k F c)) :
    ∃ d : k, s = algebraMap F Om (algebraMap k F d) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set φ : k →+* Om := (algebraMap F Om).comp (algebraMap k F) with hφ
  have hφa : ∀ x, φ x = algebraMap F Om (algebraMap k F x) := fun _ => rfl
  simp only [← hφa] at hs ⊢
  obtain ⟨c0, hc0⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    rw [hc, map_zero] at hs
    rw [map_zero]; exact pow_eq_zero_iff (NeZero.ne n) |>.1 hs
  have hc00 : c0 ≠ 0 := by rintro rfl; exact hc (by rw [← hc0, zero_pow (NeZero.ne n)])
  have hφc0 : φ c0 ≠ 0 := (map_ne_zero φ).2 hc00
  have hw : (s / φ c0) ^ n = 1 := by
    rw [div_pow, hs, ← map_pow, hc0, div_self ((map_ne_zero φ).2 hc)]
  have hζ' : IsPrimitiveRoot (φ ζ) n := hζ.map_of_injective φ.injective
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
  refine ⟨c0 * ζ ^ i, ?_⟩
  rw [map_mul, map_pow, hi, mul_div_cancel₀ _ hφc0]

theorem sig_root {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om)
    {f : F} {r : Om} (hr : r ^ n = algebraMap F Om f) (hr0 : r ≠ 0) :
    ∃ a : ZMod n, σ r = algebraMap F Om (algebraMap k F ζ) ^ a.val * r := by
  have hζ' : IsPrimitiveRoot (algebraMap F Om (algebraMap k F ζ)) n :=
    hζ.map_of_injective ((algebraMap F Om).comp (algebraMap k F)).injective
  have hw : (σ r / r) ^ n = 1 := by
    rw [div_pow, ← map_pow, hr, AlgEquiv.commutes, div_self (by rw [← hr]; exact pow_ne_zero _ hr0)]
  obtain ⟨i, hin, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
  refine ⟨(i : ZMod n), ?_⟩
  rw [ZMod.val_natCast_of_lt hin, hi, div_mul_cancel₀ _ hr0]

theorem val_unique {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) {r : Om} (hr0 : r ≠ 0)
    {a b : ZMod n}
    (h : algebraMap F Om (algebraMap k F ζ) ^ a.val * r = algebraMap F Om (algebraMap k F ζ) ^ b.val * r) :
    a = b := by
  have hζ' : IsPrimitiveRoot (algebraMap F Om (algebraMap k F ζ)) n :=
    hζ.map_of_injective ((algebraMap F Om).comp (algebraMap k F)).injective
  exact ZMod.val_injective n (hζ'.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (mul_right_cancel₀ hr0 h))

end KummerValueOnTorsion
end G
end PadicSections
