import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.GradedFinsuppSum

noncomputable section

open PowerSeries

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem coeff_sum_eulerFactorLogDeriv {R : Type} [CommRing R] {I : Type} (dg : I → ℕ) (hdg : ∀ x, 1 ≤ dg x)
    (A : I → Multiset R) (S : Finset I) (m : ℕ) (hS : ∀ x, dg x ≤ m → x ∈ S) :
    coeff m (∑ x ∈ S, eulerFactorLogDeriv dg hdg A x) = if m = 0 then 0 else
      ∑ᶠ (x : I) (_ : dg x ∣ m), (dg x : R) * ((A x).map fun a => a ^ (m / dg x)).sum := by
  classical
  rw [map_sum]
  simp_rw [eulerFactorLogDeriv_coeff]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, if_false]
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := S.filter fun x => dg x ∣ m) (fun {x} _ => by
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hS x (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h), h⟩, fun h => h.2⟩),
      Finset.sum_filter]

theorem eul_holds : Eul := by
  intro R _ I dg hdg hfin A
  set L : PowerSeries R := PowerSeries.mk fun n => ∑ᶠ (E : I →₀ ℕ)
    (_ : (E.sum fun x k => k * dg x) = n), E.prod fun x k => hC (A x) k with hL
  set t : PowerSeries R := PowerSeries.mk fun m => if m = 0 then 0 else
    ∑ᶠ (x : I) (_ : dg x ∣ m), (dg x : R) * ((A x).map fun a => a ^ (m / dg x)).sum with ht
  ext n
  have hSfin : {x | dg x ≤ n}.Finite :=
    ((Set.finite_le_nat n).biUnion fun k _ => hfin k).subset
      (fun x hx => Set.mem_biUnion (show dg x ∈ {k | k ≤ n} from hx) rfl)
  classical
  set S := hSfin.toFinset
  have hS : ∀ k ≤ n, ∀ x, dg x ≤ k → x ∈ S := fun k hk x hx =>
    hSfin.mem_toFinset.mpr (le_trans hx hk)
  have hkey := logDeriv_powerSeries_finset_prod S (eulerFactorSeries dg hdg A) (eulerFactorLogDeriv dg hdg A)
    (fun x _ => euler_logDeriv_expanded_local_factor dg hdg A x)
  have hLc : ∀ k ≤ n, coeff k L = coeff k (∏ x ∈ S, eulerFactorSeries dg hdg A x) := fun k hk => by
    rw [hL, coeff_mk, coeff_prod_eulerFactorSeries dg hdg A S k (hS k hk)]
  have htc : ∀ k ≤ n, coeff k t = coeff k (∑ x ∈ S, eulerFactorLogDeriv dg hdg A x) := fun k hk => by
    rw [ht, coeff_mk, coeff_sum_eulerFactorLogDeriv dg hdg A S k (hS k hk)]
  rw [coeff_X_mul_derivative₂, hLc n le_rfl, ← coeff_X_mul_derivative₂, hkey, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hLc ij.1 (by omega), htc ij.2 (by omega)]
