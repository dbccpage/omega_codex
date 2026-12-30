import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.VariableToZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ex_red (h : ℕ) : padicIntMvPowerSeries p h →+* MvPowerSeries (Fin h) (ZMod p) := MvPowerSeries.map PadicInt.toZMod

theorem ex_red_coeff {h : ℕ} (f : padicIntMvPowerSeries p h) (e : Fin h →₀ ℕ) :
    coeff e (ex_red h f) = PadicInt.toZMod (coeff e f) := by
  rw [ex_red, coeff_map]

theorem ex_red_X {h : ℕ} (i : Fin h) : ex_red (p := p) h (X i) = X i := by
  rw [ex_red, map_X]

theorem ex_red_eq_zero {h : ℕ} (f : padicIntMvPowerSeries p h) : ex_red h f = 0 ↔ (p : padicIntMvPowerSeries p h) ∣ f := by
  constructor
  · intro hf
    have hd : ∀ e, ∃ q : ℤ_[p], coeff e f = p * q := by
      intro e
      have h1 : coeff e f ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [RingHom.mem_ker, ← ex_red_coeff, hf, map_zero]
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
      obtain ⟨q, hq⟩ := h1
      exact ⟨q, hq⟩
    choose q hq using hd
    let g' : padicIntMvPowerSeries p h := fun e => q e
    have hg' : ∀ e, coeff e g' = q e := fun e => rfl
    refine ⟨g', ?_⟩
    ext e
    rw [← map_natCast (C (σ := Fin h) (R := ℤ_[p])), coeff_C_mul, hq, hg']
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_natCast, ← map_natCast (C (σ := Fin h) (R := ZMod p)), ZMod.natCast_self, map_zero,
      zero_mul]

theorem ex_red_surj {h : ℕ} (g : MvPowerSeries (Fin h) (ZMod p)) : ∃ f : padicIntMvPowerSeries p h, ex_red h f = g := by
  let f : padicIntMvPowerSeries p h := fun e => ((coeff e g).val : ℤ_[p])
  have hf : ∀ e, coeff e f = ((coeff e g).val : ℤ_[p]) := fun e => rfl
  refine ⟨f, ?_⟩
  ext e
  rw [ex_red_coeff, hf, map_natCast, ZMod.natCast_zmod_val]

theorem ex_p_dvd_X_mul {h : ℕ} (i : Fin h) {a : padicIntMvPowerSeries p h} (ha : (p : padicIntMvPowerSeries p h) ∣ X i * a) :
    (p : padicIntMvPowerSeries p h) ∣ a := by
  rw [← ex_red_eq_zero] at ha ⊢
  rw [map_mul, ex_red_X] at ha
  exact (mul_eq_zero.mp ha).resolve_left (ex_X_ne_zero i)

theorem ex_p_ne_zero {h : ℕ} : (p : padicIntMvPowerSeries p h) ≠ 0 := by
  intro hp
  have := congrArg (coeff (0 : Fin h →₀ ℕ)) hp
  rw [← map_natCast (C (σ := Fin h) (R := ℤ_[p])), coeff_C, if_pos rfl, map_zero] at this
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this

theorem ex_p_prime {h : ℕ} : Prime (p : padicIntMvPowerSeries p h) := by
  refine ⟨ex_p_ne_zero, ?_, ?_⟩
  · intro hu
    have := (ex_red (p := p) h).isUnit_map hu
    rw [map_natCast, ← map_natCast (C (σ := Fin h) (R := ZMod p)), ZMod.natCast_self, map_zero] at this
    exact not_isUnit_zero this
  · intro a b hab
    rw [← ex_red_eq_zero, ← ex_red_eq_zero]
    rw [← ex_red_eq_zero, map_mul] at hab
    exact mul_eq_zero.mp hab

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
