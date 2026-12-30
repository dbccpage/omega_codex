import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.PolarOrder
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace LaurentSeriesAtDisc
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1))

def HasPolarOrderLe (x : K) (a : ℕ) : Prop := ∀ n, n < -(a : ℤ) → L.co x j n = 0

def Lam (a : ℕ) (x : K) : PowerSeries S := PowerSeries.mk fun q => L.co x j ((q : ℤ) - a)

theorem lam_mul {x y : K} {a b : ℕ} (hx : HasPolarOrderLe L j x a) (hy : HasPolarOrderLe L j y b) :
    Lam L j (a + b) (x * y) = Lam L j a x * Lam L j b y := by
  ext q
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Lam, PowerSeries.coeff_mk]
  have h := L.mu x y j ((q : ℤ) - ((a + b : ℕ) : ℤ))
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (s := (Finset.range (q + 1)).image (fun u : ℕ => (u : ℤ) - a))
    (f := fun i : ℤ => L.co x j i * L.co y j ((q : ℤ) - ((a + b : ℕ) : ℤ) - i)) (by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hi
      by_cases h1 : i < -(a : ℤ)
      · rw [hx i h1, zero_mul]
      · have h2 : (q : ℤ) - ((a + b : ℕ) : ℤ) - i < -(b : ℤ) := by
          by_contra h3
          exact hi (i + a).toNat (by push_cast at h3; omega) (by push_cast at h3 ⊢; omega)
        rw [hy _ h2, mul_zero])
  rw [h.unique hs, Finset.sum_image (fun u _ v _ huv => by simpa using huv)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ≤ q := by simp at hu; omega
  congr 2
  rw [Nat.cast_sub hu']
  congr 1
  push_cast; ring

theorem lam_zero_one : Lam L j 0 (1 : K) = 1 := by
  ext q
  simp only [Lam, PowerSeries.coeff_mk, UnitCoefficientShift.co_one, PowerSeries.coeff_one, Nat.cast_zero, sub_zero]
  by_cases hq : q = 0
  · simp [hq]
  · rw [if_neg (by exact_mod_cast hq), if_neg hq]

theorem hasPolarOrderLe_one : HasPolarOrderLe L j (1 : K) 0 := by
  intro n hn; rw [UnitCoefficientShift.co_one, if_neg (by omega)]

theorem hasPolarOrderLe_mul {x y : K} {a b : ℕ} (hx : HasPolarOrderLe L j x a) (hy : HasPolarOrderLe L j y b) : HasPolarOrderLe L j (x * y) (a + b) := by
  have := PolarOrderBound.pol_mul (L := L) (x := x) (y := y) (a := a) (c := b)
  intro n hn
  have h := L.mu x y j n
  have e : (fun i : ℤ => L.co x j i * L.co y j (n - i)) = fun _ => 0 := by
    funext i
    by_cases hi : i < -(a : ℤ)
    · rw [hx i hi, zero_mul]
    · rw [hy (n - i) (by push_cast at hn; omega), mul_zero]
  rw [e] at h
  exact h.unique hasSum_zero
end LaurentSeriesAtDisc
end PadicSections.G.LocalCurveModels
