import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.PartialDerivatives
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LogarithmicDerivation

theorem theta_log {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [Algebra ℤ_[p] O] (hp : ¬ IsUnit (p : O)) {d : ℕ}
    (θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ)
    (hθ : ∀ i, (θ (.ofAdd (Pi.single i 1)) : MvPowerSeries (Fin d) O) = 1 + MvPowerSeries.X i)
    (x : Fin d → ℤ_[p]) (l : Fin d) :
    (1 + MvPowerSeries.X l) * CompatibilityTheory.MvPowerSeries.pderiv O l (θ (.ofAdd x) : MvPowerSeries (Fin d) O) =
      MvPowerSeries.C (algebraMap ℤ_[p] O (x l)) * (θ (.ofAdd x) : MvPowerSeries (Fin d) O) := by
  let Δf : (Fin d → ℤ_[p]) → MvPowerSeries (Fin d) O := fun x =>
    (1 + MvPowerSeries.X l) * CompatibilityTheory.MvPowerSeries.pderiv O l (θ (.ofAdd x) : MvPowerSeries (Fin d) O) *
      (((θ (.ofAdd x))⁻¹ : (MvPowerSeries (Fin d) O)ˣ) : MvPowerSeries (Fin d) O) - MvPowerSeries.C (algebraMap ℤ_[p] O (x l))
  have hadd : ∀ x y, Δf (x + y) = Δf x + Δf y := by
    intro x y
    have ha := Units.mul_inv (θ (.ofAdd x))
    have hb := Units.mul_inv (θ (.ofAdd y))
    simp only [Δf, ofAdd_add, map_mul, mul_inv, Units.val_mul, Derivation.leibniz, smul_eq_mul, Pi.add_apply,
      map_add]
    linear_combination ((1 + MvPowerSeries.X l) * CompatibilityTheory.MvPowerSeries.pderiv O l (θ (.ofAdd y) : MvPowerSeries (Fin d) O) *
      (((θ (.ofAdd y))⁻¹ : (MvPowerSeries (Fin d) O)ˣ) : MvPowerSeries (Fin d) O)) * ha +
      ((1 + MvPowerSeries.X l) * CompatibilityTheory.MvPowerSeries.pderiv O l (θ (.ofAdd x) : MvPowerSeries (Fin d) O) *
      (((θ (.ofAdd x))⁻¹ : (MvPowerSeries (Fin d) O)ˣ) : MvPowerSeries (Fin d) O)) * hb
  let Δh : (Fin d → ℤ_[p]) →+ MvPowerSeries (Fin d) O := AddMonoidHom.mk' Δf hadd
  have hsingle : ∀ i, Δh (Pi.single i 1) = 0 := by
    intro i
    have hu := Units.mul_inv (θ (.ofAdd (Pi.single i 1)))
    rw [hθ i] at hu
    change Δf _ = 0
    simp only [Δf, hθ i, map_add, Derivation.map_one_eq_zero, zero_add]
    by_cases h : l = i
    · subst h
      rw [MvPowerSeries.pderiv_X_self, Pi.single_eq_same, map_one, map_one, mul_one, hu, sub_self]
    · rw [MvPowerSeries.pderiv_X_of_ne (Ne.symm h), Pi.single_eq_of_ne h, map_zero, map_zero, mul_zero, zero_mul,
        sub_zero]
  have hn : ∀ n : ℕ, ∃ y, Δf x = (p : MvPowerSeries (Fin d) O) ^ n * Δf y := by
    intro n
    have hy : ∀ i, ∃ t : ℤ_[p], t * (p : ℤ_[p]) ^ n = x i - (PadicInt.appr (x i) n : ℤ_[p]) := fun i =>
      Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n (x i))
    choose y hy using hy
    have hx : x = ∑ i, (PadicInt.appr (x i) n) • (Pi.single i 1 : Fin d → ℤ_[p]) + (p ^ n : ℕ) • y := by
      funext j
      rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero])
        (by simp)]
      rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow]
      linear_combination -(hy j)
    refine ⟨y, ?_⟩
    change Δh x = _
    rw [hx, map_add, map_sum, map_nsmul]
    rw [Finset.sum_eq_zero (fun i _ => by rw [map_nsmul, hsingle, smul_zero]), zero_add, nsmul_eq_mul, Nat.cast_pow]
    rfl
  have hp' : Ideal.span {(p : O)} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  have h0 : Δf x = 0 := by
    ext e
    rw [map_zero]
    have hinf := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {(p : O)}) hp'
    have : MvPowerSeries.coeff e (Δf x) ∈ ⨅ n, Ideal.span {(p : O)} ^ n := by
      rw [Submodule.mem_iInf]
      intro n
      obtain ⟨y, hy⟩ := hn n
      rw [hy, ← map_natCast (MvPowerSeries.C (σ := Fin d) (R := O)), ← map_pow, MvPowerSeries.coeff_C_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    rwa [hinf, Ideal.mem_bot] at this
  have hv := Units.inv_mul (θ (.ofAdd x))
  simp only [Δf] at h0
  linear_combination (θ (.ofAdd x) : MvPowerSeries (Fin d) O) * h0 -
    (1 + MvPowerSeries.X l) * CompatibilityTheory.MvPowerSeries.pderiv O l (θ (.ofAdd x) : MvPowerSeries (Fin d) O) * hv

end ArtinGaloisProofs.LogarithmicDerivation
