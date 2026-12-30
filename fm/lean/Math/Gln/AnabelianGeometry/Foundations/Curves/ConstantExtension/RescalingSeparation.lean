import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs04
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RescalingZMod

namespace PadicSections
namespace G

theorem mod_mul_eq_mul_div_mod_add_mod (v f n : ℕ) (hf : 0 < f) (hn : 0 < n) :
    v % (f * n) = (f * (v / f % n) + v % f) % (f * n) := by
  have h1 := Nat.mod_lt v hf
  have h2 := Nat.mod_lt (v / f) hn
  have h3 : f * (v / f % n) + f ≤ f * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  rw [Nat.mod_eq_of_lt (by omega : f * (v / f % n) + v % f < f * n)]
  have h4 := Nat.div_add_mod v f
  have h5 := Nat.div_add_mod (v / f) n
  have h6 : v = (f * n) * (v / f / n) + (f * (v / f % n) + v % f) := by
    calc v = f * (v / f) + v % f := h4.symm
      _ = f * (n * (v / f / n) + v / f % n) + v % f := by rw [h5]
      _ = _ := by ring
  conv_lhs => rw [h6]
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : f * (v / f % n) + v % f < f * n)]

namespace KummerReductionSourceData

theorem rescalingFarExplicitShift_proof : RescalingFarExplicitShift := by
  intro q hq f hf J la hla hFar
  have : NeZero f := ⟨by omega⟩
  have hi : ∀ j n, 1 ≤ n → (la j f).val = (la j (f * n)).val % f := fun j n hn => by
    have : NeZero (f * n) := ⟨by positivity⟩
    rw [← hla j f (f * n) (Nat.one_le_iff_ne_zero.mpr (by positivity)) (dvd_mul_right f n),
      ZMod.cast_eq_val, ZMod.val_natCast]
  refine ⟨fun j n => (((la j (f * n)).val / f : ℕ) : ZMod n), ?_, ?_, ?_⟩
  · intro j m n hn hmn
    have hm : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
    have : NeZero (f * n) := ⟨by positivity⟩
    have hv : (la j (f * m)).val = (la j (f * n)).val % (f * m) := by
      rw [← hla j (f * m) (f * n) (Nat.one_le_iff_ne_zero.mpr (by positivity))
        (Nat.mul_dvd_mul_left f hmn), ZMod.cast_eq_val, ZMod.val_natCast]
    simp only
    rw [ZMod.cast_natCast hmn, hv, Nat.mod_mul_right_div_self, ZMod.natCast_mod]
  · intro j j' hne ⟨m, hm⟩
    apply hFar j j' hne
    refine ⟨f * m + ((la j f).val : ℤ) - ((la j' f).val : ℤ), fun n hn => ?_⟩
    have hfn : 1 ≤ f * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : NeZero (f * n) := ⟨by omega⟩
    rw [← hla j n (f * n) hfn (dvd_mul_left n f), ← hla j' n (f * n) hfn (dvd_mul_left n f),
      ← ZMod.cast_sub (dvd_mul_left n f)]
    suffices hs : la j (f * n) - la j' (f * n) =
        ((f * m + ((la j f).val : ℤ) - ((la j' f).val : ℤ) : ℤ) : ZMod (f * n)) by
      rw [hs, ZMod.cast_intCast (dvd_mul_left n f)]
    have hmn := hm n hn
    simp only at hmn
    have hd : (n : ℤ) ∣ (((la j (f * n)).val / f : ℕ) : ℤ) - (((la j' (f * n)).val / f : ℕ) : ℤ) - m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hmn, sub_self]
    obtain ⟨k, hk⟩ := hd
    rw [← ZMod.natCast_zmod_val (la j (f * n)), ← ZMod.natCast_zmod_val (la j' (f * n)),
      hi j n hn, hi j' n hn, ← sub_eq_zero]
    have e1 : (((la j (f * n)).val : ℕ) : ℤ) =
        f * (((la j (f * n)).val / f : ℕ) : ℤ) + (((la j (f * n)).val % f : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod _ f).symm
    have e2 : (((la j' (f * n)).val : ℕ) : ℤ) =
        f * (((la j' (f * n)).val / f : ℕ) : ℤ) + (((la j' (f * n)).val % f : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod _ f).symm
    have key : (((la j (f * n)).val : ℕ) : ℤ) - (((la j' (f * n)).val : ℕ) : ℤ) -
        (f * m + (((la j (f * n)).val % f : ℕ) : ℤ) - (((la j' (f * n)).val % f : ℕ) : ℤ)) =
        ((f * n : ℕ) : ℤ) * k := by
      rw [Nat.cast_mul]
      linear_combination e1 - e2 + (f : ℤ) * hk
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (f * n)).mpr ⟨k, key⟩
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hz
    exact hz
  · intro j n hn
    have : NeZero n := ⟨by omega⟩
    have hx : (q : ZMod ((q ^ f) ^ n - 1)) ^ (f * n) = 1 := by
      rw [pow_mul, ← Nat.cast_pow]; exact natCast_pow_eq_one_zmod_pow_sub_one₂ (q ^ f) n (Nat.one_le_pow _ _ (by omega))
    rw [ZMod.val_natCast, hi j n hn, Nat.cast_pow, ← pow_mul (q : ZMod ((q ^ f) ^ n - 1)) f, ← pow_add]
    exact zmod_pow_eq_pow_of_mod_eq _ _ _ _ hx (mod_mul_eq_mul_div_mod_add_mod _ f n (by omega) (by omega))

theorem rescalingKeepsFar_proof : RescalingKeepsFar := by
  intro q hq f hf J la hla hFar
  obtain ⟨la', h1, h2, h3⟩ := rescalingFarExplicitShift_proof q hq f hf J la hla hFar
  have : NeZero f := ⟨by omega⟩
  exact ⟨la', fun j => (la j f).val, h1, h2, fun j => ZMod.val_lt _, h3⟩

end KummerReductionSourceData
end G
end PadicSections
