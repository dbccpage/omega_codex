import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.RationalPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BirationalSections.Hilbert90

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
open Polynomial AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem primitiveRoot_pow_val_add₆ {R : Type} [CommMonoid R] {M : ℕ+} {ζ : R} (hζ : IsPrimitiveRoot ζ (M : ℕ))
    (x y : ZMod (M : ℕ)) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  haveI : NeZero (M : ℕ) := ⟨M.ne_zero⟩
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (x.val + y.val) M]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem exists_kummer_element_hilbert90 {M : ℕ+} {ζ : Ω} (hζ : IsPrimitiveRoot ζ (M : ℕ)) {χ : (Ω ≃ₐ[RatFunc K] Ω) → ZMod (M : ℕ)}
    (hχ : IsCharacterModOn (Geo K Ω) M χ) : ∃ b : Ω, b ≠ 0 ∧
      ∀ σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω, σ b = ζ ^ (χ (iota K Ω σ)).val * b := by
  have := ge_gal (K := K) (Ω := Ω)
  obtain ⟨ζ', rfl, -⟩ := ge_root_A (K := K) M.pos hζ
  have hadd : ∀ σ τ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω,
      χ (iota K Ω (σ * τ)) = χ (iota K Ω σ) + χ (iota K Ω τ) :=
    fun σ τ ↦ by rw [map_mul]; exact hχ.2 _ (ge_iota_geo σ) _ (ge_iota_geo τ)
  have h1 : χ (iota K Ω 1) = 0 := by
    have e := hadd 1 1
    rw [mul_one] at e
    linear_combination -e
  have hlc : IsLocallyConstant (fun σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω ↦ χ (iota K Ω σ)) :=
    hχ.1.comp_continuous (f := fun σ ↦ (⟨iota K Ω σ, ge_iota_geo σ⟩ : Geo K Ω))
      (ge_iota_cont.subtype_mk _)
  have hU := (hlc.isOpen_fiber 0).mem_nhds (show (1 : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) ∈
    (fun σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω ↦ χ (iota K Ω σ)) ⁻¹' {0} from h1)
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  haveI := hE
  obtain ⟨b, hb0, hb⟩ := AbsoluteGrothendieck.BirationalSectionLocalPoints.Km.hilbert90_of_trivial_on_fixingSubgroup (F := E)
    (fun σ ↦ algebraMap (AA K Ω) Ω ζ' ^ (χ (iota K Ω σ)).val)
    (fun σ ↦ pow_ne_zero _ (hζ.ne_zero M.ne_zero))
    (fun σ hσ ↦ by
      have e : χ (iota K Ω σ) = 0 := hEU hσ
      rw [e, ZMod.val_zero, pow_zero])
    (fun σ τ ↦ by rw [hadd, primitiveRoot_pow_val_add₆ hζ, map_pow, algEquiv_fixes_algebraicConstants])
  exact ⟨b, hb0, hb⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
