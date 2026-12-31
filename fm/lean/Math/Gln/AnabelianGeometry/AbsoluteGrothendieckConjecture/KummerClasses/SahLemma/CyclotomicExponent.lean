import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma
open AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F] {M : ℕ} [NeZero M]
  [IsCyclotomicExtension {M} k F] {ζ : F}

def sa_c (hζ : IsPrimitiveRoot ζ M) (τ : F ≃ₐ[k] F) : ℕ := (hζ.autToPow k τ : ZMod M).val

theorem sa_act (hζ : IsPrimitiveRoot ζ M) (τ : F ≃ₐ[k] F) {η : F} (hη : η ^ M = 1) :
    τ η = η ^ sa_c hζ τ := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
  rw [map_pow, sa_c, ← IsPrimitiveRoot.autToPow_spec k hζ τ, ← pow_mul, ← pow_mul, mul_comm]

theorem sa_comm (hζ : IsPrimitiveRoot ζ M) (σ τ : F ≃ₐ[k] F) (b : F) : σ (τ b) = τ (σ b) := by
  have h : σ * τ = τ * σ := hζ.autToPow_injective k (by rw [map_mul, map_mul, mul_comm])
  simpa [AlgEquiv.mul_apply] using congrArg (fun f : F ≃ₐ[k] F => f b) h

theorem sa_ne (u : kˣ) {β : F} (hβ : β ^ M = algebraMap k F u) : β ≠ 0 := by
  intro h
  rw [h, zero_pow (NeZero.ne M), eq_comm, map_eq_zero] at hβ
  exact u.ne_zero hβ

theorem sa_fix (hζ : IsPrimitiveRoot ζ M) (u : kˣ) {β : F} (hβ : β ^ M = algebraMap k F u)
    (σ τ : F ≃ₐ[k] F) : σ (β ^ sa_c hζ τ / τ β) = β ^ sa_c hζ τ / τ β := by
  have hb := sa_ne u hβ
  set η := σ β / β with hηdef
  have hη : η ^ M = 1 := by
    rw [hηdef, div_pow, ← map_pow, hβ, AlgEquiv.commutes,
      div_self ((map_ne_zero _).mpr u.ne_zero)]
  have hη0 : η ≠ 0 := by
    intro h; rw [h, zero_pow (NeZero.ne M)] at hη; exact zero_ne_one hη
  have hση : σ β = η * β := (div_mul_cancel₀ _ hb).symm
  rw [map_div₀, map_pow, sa_comm hζ σ τ β, hση, map_mul, sa_act hζ τ hη, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hη0)

theorem sa_desc_root (hζ : IsPrimitiveRoot ζ M) (u : kˣ) {β : F}
    (hβ : β ^ M = algebraMap k F u) (τ : F ≃ₐ[k] F) :
    ∃ t : kˣ, t ^ M = u ^ sa_c hζ τ * u⁻¹ := by
  have := IsCyclotomicExtension.isGalois {M} k F
  have := IsCyclotomicExtension.finiteDimensional {M} k F
  obtain ⟨t, ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    (fun σ => sa_fix hζ u hβ σ τ)
  have hb := sa_ne u hβ
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, div_eq_zero_iff] at ht
    rcases ht with h | h
    · exact hb (pow_eq_zero_iff'.mp h).1
    · exact hb ((map_eq_zero τ).mp h)
  refine ⟨Units.mk0 t ht0, Units.val_injective ?_⟩
  apply (algebraMap k F).injective
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val,
    map_pow, map_mul, map_inv₀, ht]
  rw [div_pow, pow_right_comm, hβ, ← map_pow τ β M, hβ, AlgEquiv.commutes, div_eq_mul_inv]

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma
