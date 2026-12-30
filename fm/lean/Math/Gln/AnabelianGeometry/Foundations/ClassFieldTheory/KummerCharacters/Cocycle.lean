import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K]

theorem galois_apply_eq_of_pow_eq_one {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (r : HE.Cl K)
    (hr : r ^ n = 1) (g : HE.GK K) : g r = r := by
  have hζ' := hζ.map_of_injective (algebraMap K (HE.Cl K)).injective
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hr
  rw [← hi, map_pow, AlgEquiv.commutes]

theorem galois_div_self_eq_of_pow_eq_pow {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {y y' : HE.Cl K} (hy : y ≠ 0) (hyy : y ^ n = y' ^ n) (g : HE.GK K) :
    g y' / y' = g y / y := by
  have hy' : y' ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hyy
    exact hy ((pow_eq_zero_iff (NeZero.ne n)).1 hyy)
  have hr : (y' / y) ^ n = 1 := by rw [div_pow, ← hyy, div_self (pow_ne_zero _ hy)]
  have h1 := galois_apply_eq_of_pow_eq_one hζ _ hr g
  have hgy : g y ≠ 0 := by simpa using hy
  rw [map_div₀, div_eq_div_iff hgy hy] at h1
  rw [div_eq_div_iff hy' hy]
  linear_combination h1

def chosenNthRoot (n : ℕ) (a : HE.Cl K) : HE.Cl K :=
  if h : 0 < n then Classical.choose (IsAlgClosed.exists_pow_nat_eq a h) else 0

theorem chosenNthRoot_pow {n : ℕ} (hn : 0 < n) (a : HE.Cl K) : chosenNthRoot n a ^ n = a := by
  unfold chosenNthRoot
  rw [dif_pos hn]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq a hn)

theorem chosenNthRoot_ne {n : ℕ} (hn : 0 < n) (a : K) (ha : a ≠ 0) :
    chosenNthRoot n (algebraMap K (HE.Cl K) a) ≠ 0 := by
  intro h
  have := chosenNthRoot_pow hn (algebraMap K (HE.Cl K) a)
  rw [h, zero_pow hn.ne'] at this
  exact ha ((algebraMap K (HE.Cl K)).injective (by rw [← this, map_zero]))

theorem galois_nthRoot_pow_eq {n : ℕ} (hn : 0 < n) (h : Kˣ) (g : HE.GK K) :
    (g (chosenNthRoot n (algebraMap K (HE.Cl K) (h : K)))) ^ n =
      (chosenNthRoot n (algebraMap K (HE.Cl K) (h : K))) ^ n := by
  rw [← map_pow, chosenNthRoot_pow hn, AlgEquiv.commutes]

end FunctionFieldLFunctionRoots
end G
end PadicSections
