import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.LargeBaseField

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem localExpansion_ne_zero {ka K : Type} [Field ka] [Field K] [Algebra ka K] (z : B.HPlace ka K)
    (ex : z.1 →+* PowerSeries ka) (t : z.1) (ht : B.IsUnif z (t : K)) (hxt : ex t = PowerSeries.X)
    (hdiv : ∀ f : K, f ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K f D) (y : z.1) (hy : y ≠ 0) : ex y ≠ 0 := by
  intro h0
  have hstep : ∀ m : ℕ, ∃ w : z.1, y = t ^ m * w ∧ ex w = 0 := by
    intro m
    induction m with
    | zero => exact ⟨y, by simp, h0⟩
    | succ m ih =>
      obtain ⟨w, hw, hw0⟩ := ih
      have hnu : ¬ IsUnit w := by
        intro hu
        have := hu.map ex
        rw [hw0] at this
        exact not_isUnit_zero this
      have hlt : z.1.valuation (w : K) < 1 := (ValuationSubring.valuation_lt_one_iff z.1 w).1 hnu
      have hle : z.1.valuation (w : K) ≤ z.1.valuation (t : K) := ht.2 _ hlt
      have ht0 : (t : K) ≠ 0 := by
        intro h
        have : t = 0 := Subtype.ext h
        rw [this, map_zero] at hxt
        exact PowerSeries.X_ne_zero hxt.symm
      have hmem : (w : K) / t ∈ z.1 := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ hle zero_le
      set w' : z.1 := ⟨(w : K) / t, hmem⟩
      have hww : w = t * w' := Subtype.ext (by simp [w', mul_div_cancel₀ _ ht0])
      refine ⟨w', by rw [hw, hww, pow_succ, mul_assoc], ?_⟩
      have : ex t * ex w' = 0 := by rw [← map_mul, ← hww, hw0]
      rw [hxt] at this
      exact (mul_eq_zero.1 this).resolve_left PowerSeries.X_ne_zero
  have hy0 : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨D, hD⟩ := hdiv _ hy0
  have hv := hD z _ ht
  have ht0 : (t : K) ≠ 0 := by
    intro h
    have : t = 0 := Subtype.ext h
    rw [this, map_zero] at hxt
    exact PowerSeries.X_ne_zero hxt.symm
  set a := z.1.valuation (t : K) with ha
  have ha0 : a ≠ 0 := by simpa [ha] using ht0
  have ha1 : a < 1 := ht.1
  set n := D z
  obtain ⟨w, hw, -⟩ := hstep (n.toNat + 1)
  have hle : a ^ n ≤ a ^ (n.toNat + 1) := by
    rw [← hv, hw]
    push_cast
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff z.1 _).2 w.2)
  have hk : ((n.toNat + 1 : ℕ) : ℤ) = n + (((n.toNat + 1 : ℕ) : ℤ) - n) := by ring
  set k : ℕ := ((((n.toNat + 1 : ℕ) : ℤ) - n)).toNat
  have hk1 : 1 ≤ k := by omega
  have hk2 : (((n.toNat + 1 : ℕ) : ℤ) - n) = (k : ℤ) := by omega
  have hle2 : a ^ n ≤ a ^ n * a ^ k := by
    rw [← zpow_natCast a (n.toNat + 1), hk, zpow_add₀ ha0, hk2, zpow_natCast] at hle
    exact hle
  have hpos : a ^ n ≠ 0 := zpow_ne_zero _ ha0
  have h1 : 1 ≤ a ^ k := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have := mul_lt_mul_of_pos_left hc (zero_lt_iff.2 hpos)
    rw [mul_one] at this
    exact absurd hle2 (not_le.2 this)
  have : a ^ k ≤ a := by
    calc a ^ k = a * a ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
      _ ≤ a * 1 := by gcongr; exact pow_le_one' ha1.le _
      _ = a := mul_one a
  exact absurd (h1.trans this) (not_le.2 ha1)

theorem exists_hahnSeries_ringHom_extending_expansion {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] (z : B.HPlace ka K)
    (ex : z.1 →+* PowerSeries ka) (t : z.1) (ht : B.IsUnif z (t : K)) (hxt : ex t = PowerSeries.X)
    (hdiv : ∀ f : K, f ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K f D) :
    ∃ θ : K →+* HahnSeries ℚ k, ∀ w : z.1, θ (w : K) = hS (ex w) := by
  set φ : z.1 →+* HahnSeries ℚ k := ((HahnSeries.ofPowerSeries ℚ k).comp (PowerSeries.map (algebraMap ka k))).comp ex
  have hφ : ∀ w, φ w = hS (ex w) := fun w => rfl
  have hu : ∀ y ∈ nonZeroDivisors z.1, IsUnit (φ y) := by
    intro y hy
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have he := localExpansion_ne_zero z ex t ht hxt hdiv y hy0
    refine isUnit_iff_ne_zero.2 fun h => he ?_
    have h2 : PowerSeries.map (algebraMap ka k) (ex y) = 0 :=
      HahnSeries.ofPowerSeries_injective (Γ := ℚ) (by rw [map_zero]; simpa [φ] using h)
    ext n
    have := congrArg (PowerSeries.coeff n) h2
    rw [PowerSeries.coeff_map, map_zero] at this
    simpa using (FaithfulSMul.algebraMap_injective ka k) (by simpa using this)
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun y hy => by
    by_contra h0
    exact (hu y (mem_nonZeroDivisors_of_ne_zero h0)).ne_zero hy
  refine ⟨IsFractionRing.lift (A := z.1) (K := K) (g := φ) hinj, fun w => ?_⟩
  rw [← hφ]
  exact IsFractionRing.lift_algebraMap (K := K) hinj w

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
