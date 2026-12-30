import Gln.GaussianModel.ArthurParameters.Degeneration.CriticalValueNotCoupling
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Main
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.Main

namespace ArthurParameters.Cut
open RamanujanBound Variety

instance [GoodAveraging] : Bound where
  out {k} _ _ _ p hp _ fin {X} _ {Γ Ω} _ _ _ {C} _ 𝒞 _ L _ {T} 𝒦 x z {ℓ n} dual pos profile dim u v le l := by
    have := L.projective
    have := L.integral
    have := L.small
    have : IsGround k := ⟨fun {a} ne => by
      obtain ⟨j, pos, e⟩ := fin.out a
      have l := Nat.one_lt_pow pos.ne' hp.out.one_lt
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ j - 1, by omega, mul_right_cancel₀ ne (by rw [pow_sub_one_mul (by omega), e, one_mul])⟩⟩
    obtain ⟨t, mem, h⟩ := Carrier.exists_gap p (𝒦.degenerates p z) dual pos profile dim le l
    exact ⟨t, mem, fun H _ _ ρ weak => h H ρ (lefschetz p C 𝒞 weak)⟩

end ArthurParameters.Cut
