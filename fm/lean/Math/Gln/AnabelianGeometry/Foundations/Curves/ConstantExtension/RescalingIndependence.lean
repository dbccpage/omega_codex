import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs04
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RescalingZMod

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem rescalingKeepsIndependence_proof : RescalingKeepsIndependence := by
  intro q hq f hf t s hs hInd kk hk N₁ hN M cc mu' hmu' hrel
  apply hInd kk hk N₁ hN M cc (fun m n => (f : ZMod n) * mu' m n) ?_ ?_
  · intro m a b hb hab
    rw [ZMod.cast_mul hab, ZMod.cast_natCast hab, hmu' m a b hb hab]
  · intro n hn w
    have hfn : 1 ≤ f * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : NeZero (q ^ (f * n) - 1) :=
      ⟨by have := Nat.one_lt_pow (by omega : f * n ≠ 0) (by omega : 1 < q); omega⟩
    have : NeZero n := ⟨by omega⟩
    have hL : ∀ i, (ZMod.cast (ZMod.cast (s i w (f * n)) : ZMod ((q ^ f) ^ n - 1)) : ZMod (q ^ n - 1)) =
        s i w n := fun i => by
      rw [zmod_cast_cast_of_dvd (pow_sub_one_dvd_pow_pow_sub_one q f n), hs i w n (f * n) hfn (dvd_mul_left n f)]
    have hR : ∀ m, ((q ^ f : ℕ) : ZMod (q ^ n - 1)) ^ (mu' m n).val =
        (q : ZMod (q ^ n - 1)) ^ ((f : ZMod n) * mu' m n).val := fun m => by
      rw [Nat.cast_pow, ← pow_mul]
      exact zmod_pow_eq_pow_of_mod_eq _ n _ _ (natCast_pow_eq_one_zmod_pow_sub_one₂ q n (by omega)) (zmod_val_natCast_mul_mod n f _).symm
    have h := congrArg (ZMod.castHom (pow_sub_one_dvd_pow_pow_sub_one q f n) (ZMod (q ^ n - 1))) (hrel n hn w)
    simp only [map_mul, map_sum, map_intCast, map_natCast, map_pow, ZMod.castHom_apply] at h
    simp only [hL, hR] at h
    exact h

end KummerReductionSourceData
end G
end PadicSections
