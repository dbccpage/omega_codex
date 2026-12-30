import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CoefficientRingDVR

open Polynomial

variable (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

abbrev padicIntAlgebra₃ : Algebra ℤ_[l] E := ((algebraMap ℚ_[l] E).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra

attribute [local instance] padicIntAlgebra₃

instance towZ : IsScalarTower ℤ_[l] ℚ_[l] E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

variable {l E}

theorem mem_integers_iff_isIntegral_padicInt (x : E) : HR.IsIntegralOverPadicInt l x ↔ IsIntegral ℤ_[l] x := by
  constructor
  · rintro ⟨f, hf, h0⟩
    refine ⟨f, hf, ?_⟩
    rw [eval_map] at h0
    exact h0
  · rintro ⟨f, hf, h0⟩
    refine ⟨f, hf, ?_⟩
    rw [eval_map]
    exact h0

theorem norm_le_of_int {x : E} (hx : IsIntegral ℤ_[l] x) : spectralNorm ℚ_[l] E x ≤ 1 := by
  have hm := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[l] hx
  unfold spectralNorm
  rw [spectralValue_le_one_iff (minpoly.monic (hx.tower_top (A := ℚ_[l])))]
  intro n
  rw [hm, coeff_map]
  exact ((minpoly ℤ_[l] x).coeff n).2

theorem int_of_norm_le {x : E} (hx : spectralNorm ℚ_[l] E x ≤ 1) : IsIntegral ℤ_[l] x := by
  have hi : IsIntegral ℚ_[l] x := Algebra.IsIntegral.isIntegral x
  have hmon := minpoly.monic hi
  unfold spectralNorm at hx
  rw [spectralValue_le_one_iff hmon] at hx
  have hl : minpoly ℚ_[l] x ∈ lifts (algebraMap ℤ_[l] ℚ_[l]) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hx n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hmon
  refine ⟨q, hqm, ?_⟩
  have h2 : (algebraMap ℤ_[l] E) = (algebraMap ℚ_[l] E).comp (algebraMap ℤ_[l] ℚ_[l]) := rfl
  rw [h2, ← eval₂_map, hq]
  exact minpoly.aeval ℚ_[l] x

end CoefficientRingDVR
end G
end PadicSections

namespace PadicSections
namespace G
namespace CoefficientRingDVR

open Polynomial

attribute [local instance] padicIntAlgebra₃

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

local notation "NN" => spectralNorm ℚ_[l] E
local notation "OO" => integralClosure ℤ_[l] E

theorem nmul (x y : E) : NN (x * y) = NN x * NN y := by
  have := spectralAlgNorm_mul (K := ℚ_[l]) (L := E) x y
  simpa only [spectralAlgNorm_def] using this

theorem nle (o : OO) : NN (o : E) ≤ 1 := norm_le_of_int o.2

theorem unit_iff (o : OO) : IsUnit o ↔ NN (o : E) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : OO) : E) * ((u⁻¹ : OOˣ) : OO) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
    have h2 := congrArg NN h1
    rw [nmul, spectralNorm_one] at h2
    have a := nle (u : OO)
    have b := nle ((u⁻¹ : OOˣ) : OO)
    have c := spectralNorm_nonneg (K := ℚ_[l]) ((u : OO) : E)
    have d := spectralNorm_nonneg (K := ℚ_[l]) (((u⁻¹ : OOˣ) : OO) : E)
    nlinarith
  · intro h
    have h0 : (o : E) ≠ 0 := by
      intro h0; rw [h0, spectralNorm_zero] at h; exact zero_ne_one h
    have hi : NN ((o : E)⁻¹) = 1 := by
      have h3 : (o : E) * (o : E)⁻¹ = 1 := mul_inv_cancel₀ h0
      have h4 := congrArg NN h3
      rw [nmul, spectralNorm_one, h, one_mul] at h4
      exact h4
    have hint : IsIntegral ℤ_[l] ((o : E)⁻¹) := int_of_norm_le hi.le
    exact IsUnit.of_mul_eq_one (⟨_, hint⟩ : OO) (Subtype.ext (mul_inv_cancel₀ h0))

theorem nonunit_lt (o : OO) (h : o ∈ nonunits OO) : NN (o : E) < 1 :=
  lt_of_le_of_ne (nle o) (fun he => h ((unit_iff o).2 he))

instance locO : IsLocalRing OO := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hab
  have h1 := nonunit_lt a ha
  have h2 := nonunit_lt b hb
  have h3 : NN ((a + b : OO) : E) < 1 := by
    rw [Subalgebra.coe_add]
    exact lt_of_le_of_lt (isNonarchimedean_spectralNorm (K := ℚ_[l]) (a : E) (b : E)) (max_lt h1 h2)
  exact (ne_of_lt h3) ((unit_iff _).1 hab)

end CoefficientRingDVR
end G
end PadicSections

namespace PadicSections
namespace G
namespace CoefficientRingDVR

open Polynomial

attribute [local instance] padicIntAlgebra₃

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

local notation "NN" => spectralNorm ℚ_[l] E
local notation "OO" => integralClosure ℤ_[l] E

theorem isDedekindDomain_coefficientRing : IsDedekindDomain OO := integralClosure.isDedekindDomain ℤ_[l] ℚ_[l] E

theorem integerRing_finite_padicInt : Module.Finite ℤ_[l] OO := IsIntegralClosure.finite ℤ_[l] ℚ_[l] E OO

theorem isDiscreteValuationRing_integerRing : IsDiscreteValuationRing OO := by
  have := isDedekindDomain_coefficientRing (l := l) (E := E)
  refine { not_a_field' := ?_ }
  intro hb
  have hlE : NN ((l : OO) : E) = (l : ℝ)⁻¹ := by
    have : ((l : OO) : E) = algebraMap ℚ_[l] E (l : ℚ_[l]) := by simp
    rw [this, spectralNorm_extends, Padic.norm_p]
  have hmem : (l : OO) ∈ IsLocalRing.maximalIdeal OO := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    rw [unit_iff, hlE] at hu
    have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    rw [inv_eq_one] at hu
    linarith
  rw [hb, Ideal.mem_bot] at hmem
  have : ((l : OO) : E) = 0 := by rw [hmem]; rfl
  rw [this, spectralNorm_zero] at hlE
  have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have := inv_pos.2 this
  linarith

theorem padicIntegerRingExists_holds : GeometricTowerFields.PadicIntegerRingExists := by
  intro l _ E _ _ _
  letI := padicIntAlgebra₃ l E
  refine ⟨integralClosure ℤ_[l] E, inferInstance, inferInstance, isDiscreteValuationRing_integerRing, inferInstance, integerRing_finite_padicInt,
    (integralClosure ℤ_[l] E).val.toRingHom, Subtype.val_injective, ?_⟩
  intro x hx
  exact ⟨⟨x, (mem_integers_iff_isIntegral_padicInt x).1 hx⟩, rfl⟩

end CoefficientRingDVR
end G
end PadicSections
