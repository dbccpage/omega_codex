import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.NonnegativeOrder

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace PlaceOrderComparison

open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

theorem ord_eq {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    [Field L] [Algebra k L] [Algebra K L] (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m)
    (p b : ℕ) (hT : T.IsBoundedTestData p b) (hD : DualNodeData.IsCompatibleDualData T c D)
    (h2 : ∀ x, B.IsUnif x (algebraMap K L (T.pi (c.bl x) : K)))
    (h3 : ∀ v, {x | c.bl x = v}.ncard = v.deg)
    (h5 : ∀ (E : B.HDiv ka K) (E' : B.HDiv k L), (∀ x, E' x = E (c.bl x)) →
      B.LSp E' = Submodule.span k (algebraMap K L '' (B.LSp E : Set K)))
    (y : L) (hy0 : y ≠ 0) (m : ℤ)
    (hv : D.z.1.valuation y = D.z.1.valuation (algebraMap K L (T.pi T.z : K)) ^ m) :
    (D.θ y).orderTop = ((m : ℚ) : WithTop ℚ) := by
  set π : L := algebraMap K L (T.pi T.z : K) with hπ
  have hπ0 : π ≠ 0 := by
    rw [hπ]; exact (map_ne_zero _).2 (Units.ne_zero _)
  have hvπ0 : D.z.1.valuation π ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  set u : L := y * π ^ (-m) with hu
  have hvu : D.z.1.valuation u = 1 := by
    rw [hu, map_mul, map_zpow₀, hv, ← zpow_add₀ hvπ0]; simp
  have hu0 : u ≠ 0 := by
    intro h; rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have hmu : u ∈ D.z.1 := (D.z.1.valuation_le_one_iff u).1 hvu.le
  have hmu' : u⁻¹ ∈ D.z.1 := (D.z.1.valuation_le_one_iff u⁻¹).1 (by rw [map_inv₀, hvu, inv_one])
  have n1 := SubringNonnegativity.th_nonneg_of_mem T c D p b hT hD h2 h3 h5 u hmu
  have n2 := SubringNonnegativity.th_nonneg_of_mem T c D p b hT hD h2 h3 h5 u⁻¹ hmu'
  have hprod : D.θ u * D.θ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  have hθu0 : D.θ u ≠ 0 := by intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  have hθu0' : D.θ u⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact zero_ne_one hprod
  have hsum : (D.θ u).orderTop + (D.θ u⁻¹).orderTop = 0 := by
    rw [← HahnSeries.orderTop_mul, hprod]; simp
  have hu_ord : (D.θ u).orderTop = 0 := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hθu0] at n1 hsum ⊢
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hθu0'] at n2 hsum
    have a1 : (0:ℚ) ≤ (D.θ u).order := by exact_mod_cast n1
    have a2 : (0:ℚ) ≤ (D.θ u⁻¹).order := by exact_mod_cast n2
    have a3 : (D.θ u).order + (D.θ u⁻¹).order = 0 := by exact_mod_cast hsum
    have : (D.θ u).order = 0 := by linarith
    rw [this]; rfl
  have hθπ : D.θ π = HahnSeries.single (1 : ℚ) (1 : k) := by
    rw [hπ, hD.2.1]; exact hT.2.2.2.2.2.2.1
  have key : y * π ^ (-m).toNat = u * π ^ m.toNat := by
    rw [hu, mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hπ0]
    have : (-m + (m.toNat : ℤ)) = ((-m).toNat : ℤ) := by omega
    rw [this]
  have k2 := congrArg (fun w => (D.θ w).orderTop) key
  simp only [map_mul, map_pow, hθπ, HahnSeries.single_pow, one_pow, HahnSeries.orderTop_mul, hu_ord,
    HahnSeries.orderTop_single one_ne_zero, zero_add] at k2
  have hθy0 : D.θ y ≠ 0 := by
    intro h; apply hy0; exact (map_eq_zero_iff _ (D.θ : L →+* HahnSeries ℚ k).injective).1 h
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hθy0] at k2 ⊢
  have k3 : (D.θ y).order + (((-m).toNat : ℕ) • (1 : ℚ)) = ((m.toNat : ℕ) • (1 : ℚ)) := by exact_mod_cast k2
  simp only [nsmul_eq_mul, mul_one] at k3
  have : (D.θ y).order = (m : ℚ) := by
    have e : (m : ℚ) = (m.toNat : ℚ) - ((-m).toNat : ℚ) := by
      have : m = (m.toNat : ℤ) - ((-m).toNat : ℤ) := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [e]; linarith
  rw [this]

end PlaceOrderComparison
end G
end PadicSections
