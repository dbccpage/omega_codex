import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.PeriodicPointValues

noncomputable section

namespace PadicSections
namespace G
namespace ResidueTwist

open B V Function FiniteOrbitPeriodicity

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

def PsiProp (D0 : HDiv kb F) (ψ : kb → F) : Prop :=
  (∀ x y, ψ (x + y) = ψ x + ψ y) ∧
    (∀ c x, c ^ X.Q = c → ψ (c * x) = algebraMap kb F c * ψ x) ∧
    ∀ x, x ^ (X.Q ^ X.d) = x → InL D0 (ψ x) ∧ X.s.σ (ψ x) = ψ x ∧ IsValueAtPlace X.W0 (ψ x) x ∧
      ∀ W ∈ X.T, (¬ ∃ i, (HPlace.push X.s)^[i] X.W0 = W) → IsValueAtPlace W (ψ x) 0

def Good (D0 : HDiv kb F) (f : F) : Prop :=
  f ≠ 0 ∧ X.s.σ f = f ∧ InL D0 f ∧ ∀ W ∈ X.T, W.1.valuation f = 1

def OrbitValueTwist (ψ : kb → F) (μ : kb) (f : F) : F := f + ψ ((μ - 1) * ConstantBaseChange.residueValue X.W0 f)

theorem negOnePowQ (j : ℕ) : (-1 : kb) ^ (X.Q ^ j) = -1 := by
  have h := X.add_pow_Q_pow 1 (-1) j
  rw [add_neg_cancel, one_pow, zero_pow (pow_ne_zero _ (by have := X.hQ2; omega))] at h
  linear_combination -h

theorem sub_one_pow_Q_pow_d_eq {μ : kb} (hμ : μ ^ (X.Q ^ X.d) = μ) : (μ - 1) ^ (X.Q ^ X.d) = μ - 1 := by
  rw [sub_eq_add_neg, X.add_pow_Q_pow, hμ, negOnePowQ X X.d]

theorem val_fix {f : F} (hf : X.s.σ f = f) {c : kb} (hc : IsValueAtPlace X.W0 f c) :
    c ^ (X.Q ^ X.d) = c := by
  have h := ResidueValueDivisor.isVal_push_iterate_pow X.s X.frob X.d hc
  rw [iterate_fixed hf, show (HPlace.push X.s)^[X.d] X.W0 = X.W0 from
    isPeriodicPt_minimalPeriod _ _] at h
  exact valueAtPlace_unique h hc

theorem good_val {D0 : HDiv kb F} {f : F} (hf : Good X D0 f) {W : HPlace kb F} (hW : W ∈ X.T) :
    IsValueAtPlace W f (ConstantBaseChange.residueValue W f) ∧ ConstantBaseChange.residueValue W f ≠ 0 := by
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := CBaseT_base kb F X.fin
  have h1 := isValue_unitValueAtPlace W (hdeg W) (hf.2.2.2 W hW)
  rw [ResidueValueDivisor.resV_eq_of_isVal h1]
  exact ⟨h1, unitValueAtPlace_ne_zero W f⟩

theorem psi_zero {D0 : HDiv kb F} {ψ : kb → F} (hψ : PsiProp X D0 ψ) : ψ 0 = 0 := by
  have := hψ.1 0 0
  rw [add_zero] at this
  linear_combination -this

variable {X}
variable {D0 : HDiv kb F} {ψ : kb → F}

theorem A_val (hψ : PsiProp X D0 ψ) {f : F} (hf : Good X D0 f) {μ : kb}
    (hμ : μ ^ (X.Q ^ X.d) = μ) :
    IsValueAtPlace X.W0 (OrbitValueTwist X ψ μ f) (μ * ConstantBaseChange.residueValue X.W0 f) := by
  obtain ⟨hc, -⟩ := good_val X hf X.hW0
  have hcf := val_fix X hf.2.1 hc
  have hy : ((μ - 1) * ConstantBaseChange.residueValue X.W0 f) ^ (X.Q ^ X.d) = (μ - 1) * ConstantBaseChange.residueValue X.W0 f := by
    rw [mul_pow, sub_one_pow_Q_pow_d_eq X hμ, hcf]
  have := ResidueValueDivisor.isValue_add hc (hψ.2.2 _ hy).2.2.1
  unfold OrbitValueTwist
  convert this using 1
  ring

theorem A_good (hψ : PsiProp X D0 ψ) {f : F} (hf : Good X D0 f) {μ : kb} (hμ0 : μ ≠ 0)
    (hμ : μ ^ (X.Q ^ X.d) = μ) : Good X D0 (OrbitValueTwist X ψ μ f) := by
  obtain ⟨hc, hc0⟩ := good_val X hf X.hW0
  have hcf := val_fix X hf.2.1 hc
  have hy : ((μ - 1) * ConstantBaseChange.residueValue X.W0 f) ^ (X.Q ^ X.d) = (μ - 1) * ConstantBaseChange.residueValue X.W0 f := by
    rw [mul_pow, sub_one_pow_Q_pow_d_eq X hμ, hcf]
  obtain ⟨hL, hσ, -, hoff⟩ := hψ.2.2 _ hy
  have hval0 := A_val hψ hf hμ
  have hμc : μ * ConstantBaseChange.residueValue X.W0 f ≠ 0 := mul_ne_zero hμ0 hc0
  have hfix : X.s.σ (OrbitValueTwist X ψ μ f) = OrbitValueTwist X ψ μ f := by
    unfold OrbitValueTwist; rw [map_add, hf.2.1, hσ]
  have hT : ∀ W ∈ X.T, W.1.valuation (OrbitValueTwist X ψ μ f) = 1 := by
    intro W hW
    by_cases ho : ∃ i, (HPlace.push X.s)^[i] X.W0 = W
    · obtain ⟨i, rfl⟩ := ho
      have := ResidueValueDivisor.isVal_push_iterate_pow X.s X.frob i hval0
      rw [iterate_fixed hfix] at this
      exact valuation_eq_one_of_value_ne_zero₆ this (pow_ne_zero _ hμc)
    · obtain ⟨hcW, hcW0⟩ := good_val X hf hW
      have := ResidueValueDivisor.isValue_add hcW (hoff W hW ho)
      rw [add_zero] at this
      exact valuation_eq_one_of_value_ne_zero₆ this hcW0
  refine ⟨?_, hfix, ?_, hT⟩
  · intro h0
    have := hT X.W0 X.hW0
    rw [h0, map_zero] at this
    exact zero_ne_one this
  · unfold OrbitValueTwist
    exact (K.mem_riemannRochSpace_iff_inL₇ D0 _).1
      (add_mem ((K.mem_riemannRochSpace_iff_inL₇ D0 _).2 hf.2.2.1) ((K.mem_riemannRochSpace_iff_inL₇ D0 _).2 hL))

theorem A_inv (hψ : PsiProp X D0 ψ) {f : F} (hf : Good X D0 f) {μ : kb} (hμ0 : μ ≠ 0)
    (hμ : μ ^ (X.Q ^ X.d) = μ) : OrbitValueTwist X ψ μ⁻¹ (OrbitValueTwist X ψ μ f) = f := by
  have hr := ResidueValueDivisor.resV_eq_of_isVal (A_val hψ hf hμ)
  have e1 : OrbitValueTwist X ψ μ⁻¹ (OrbitValueTwist X ψ μ f) =
      f + (ψ ((μ - 1) * ConstantBaseChange.residueValue X.W0 f) + ψ ((μ⁻¹ - 1) * (μ * ConstantBaseChange.residueValue X.W0 f))) := by
    rw [show OrbitValueTwist X ψ μ⁻¹ (OrbitValueTwist X ψ μ f) = OrbitValueTwist X ψ μ f +
      ψ ((μ⁻¹ - 1) * ConstantBaseChange.residueValue X.W0 (OrbitValueTwist X ψ μ f)) from rfl, hr]
    unfold OrbitValueTwist; ring
  rw [e1, ← hψ.1]
  have e : (μ - 1) * ConstantBaseChange.residueValue X.W0 f + (μ⁻¹ - 1) * (μ * ConstantBaseChange.residueValue X.W0 f) = 0 := by
    rw [show (μ⁻¹ - 1) * (μ * ConstantBaseChange.residueValue X.W0 f) = (μ⁻¹ * μ) * ConstantBaseChange.residueValue X.W0 f -
      μ * ConstantBaseChange.residueValue X.W0 f by ring, inv_mul_cancel₀ hμ0]
    ring
  rw [e, psi_zero X hψ, add_zero]

theorem A_smul (hψ : PsiProp X D0 ψ) {f : F} (hf : Good X D0 f) (μ : kb) {c : kb}
    (hc : c ^ X.Q = c) : OrbitValueTwist X ψ μ (algebraMap kb F c * f) = algebraMap kb F c * OrbitValueTwist X ψ μ f := by
  have hr : ConstantBaseChange.residueValue X.W0 (algebraMap kb F c * f) = c * ConstantBaseChange.residueValue X.W0 f :=
    ResidueValueDivisor.resV_eq_of_isVal (ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap X.W0 c) (good_val X hf X.hW0).1)
  unfold OrbitValueTwist
  rw [hr, show (μ - 1) * (c * ConstantBaseChange.residueValue X.W0 f) = c * ((μ - 1) * ConstantBaseChange.residueValue X.W0 f) by ring,
    hψ.2.1 c _ hc]
  ring

theorem good_smul {f : F} (hf : Good X D0 f) {c : kb} (hc0 : c ≠ 0) (hc : c ^ X.Q = c) :
    Good X D0 (algebraMap kb F c * f) :=
  ⟨mul_ne_zero ((map_ne_zero _).2 hc0) hf.1,
    by rw [map_mul, X.frob, ← map_pow, hc, hf.2.1],
    FrobeniusTwistData₂.inL_const_mul hf.2.2.1 c,
    fun W hW => by rw [map_mul, place_valuation_nonzero_const W hc0, one_mul]; exact hf.2.2.2 W hW⟩

theorem good_same_div {f f' : F} (hf : Good X D0 f) (hf' : Good X D0 f') {D : HDiv kb F}
    (hD : IsDivOf kb F f D) (hD' : IsDivOf kb F f' D) :
    ∃ c : kb, c ≠ 0 ∧ c ^ X.Q = c ∧ f' = algebraMap kb F c * f := by
  obtain ⟨-, hu, -, hL0, -, -, -⟩ := CBaseT_base kb F X.fin
  have hq := isDivOf_div_sub₄ hD' hD
  rw [sub_self] at hq
  obtain ⟨c, hc⟩ := ResidueValueDivisor.const_of_div_zero hL0 hu hq
  have hff : f' = algebraMap kb F c * f := by rw [← hc, div_mul_cancel₀ _ hf.1]
  refine ⟨c, ?_, ?_, hff⟩
  · rintro rfl
    rw [map_zero, zero_mul] at hff
    exact hf'.1 hff
  · have h1 : X.s.σ (f' / f) = f' / f := by rw [map_div₀, hf.2.1, hf'.2.1]
    rw [hc, X.frob, ← map_pow] at h1
    exact (algebraMap kb F).injective h1

end ResidueTwist
end G
end PadicSections
