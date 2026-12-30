import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.Part01

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem exists_monoidHom_units_leftInverse_of_injective {k : Type} [Field k] [IsAlgClosed k] {G : Type} [CommGroup G] (R : Subgroup kˣ)
    (j : R →* G) (hj : Function.Injective j) : ∃ θ : G →* kˣ, ∀ r, θ (j r) = r := by
  let _ : DivisibleBy (Additive kˣ) ℤ := divisibleByOfSMulRightSurj (A := Additive kˣ) (α := ℤ) (fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : kˣ) : k) (Int.natAbs_pos.2 hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (Int.natAbs_pos.2 hn).ne'] at hz
      exact (Additive.toMul a).ne_zero hz.symm
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul]
      ext
      rw [h, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, hz]
    · refine ⟨Additive.ofMul (Units.mk0 z hz0)⁻¹, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul]
      ext
      rw [h, inv_zpow', neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, hz])
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive j) hj (MonoidHom.toAdditive R.subtype)
  refine ⟨MonoidHom.toAdditive.symm h, fun r => ?_⟩
  have := congrArg (fun φ : Additive R →+ Additive kˣ => φ (Additive.ofMul r)) hh
  simp at this
  exact congrArg Additive.toMul this

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
