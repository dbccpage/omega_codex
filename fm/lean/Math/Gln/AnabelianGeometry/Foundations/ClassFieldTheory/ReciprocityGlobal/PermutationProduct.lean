import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem prod_zpow_eq_one_of_perm_pow {X k : Type} [Field k] (T : Finset X) (π πi : X → X)
    (hπ : ∀ P ∈ T, π P ∈ T) (hπi : ∀ P ∈ T, πi P ∈ T) (h1 : ∀ P ∈ T, π (πi P) = P)
    (h2 : ∀ P ∈ T, πi (π P) = P) (q : ℕ) (c : X → k) (hc0 : ∀ P ∈ T, c P ≠ 0)
    (hcq : ∀ P ∈ T, c (π P) = c P ^ q) (U Y : X → ℤ)
    (hU : ∀ P ∈ T, U P = Y (πi P) - q * Y P) :
    ∏ P ∈ T, c P ^ U P = 1 := by
  have hA : ∏ P ∈ T, c P ^ Y (πi P) = ∏ Q ∈ T, c (π Q) ^ Y Q :=
    Finset.prod_nbij' πi π hπi hπ (fun P hP => h1 P hP) (fun P hP => h2 P hP)
      (fun P hP => by rw [h1 P hP])
  have hB : ∏ Q ∈ T, c (π Q) ^ Y Q = ∏ Q ∈ T, c Q ^ ((q : ℤ) * Y Q) :=
    Finset.prod_congr rfl fun Q hQ => by rw [hcq Q hQ, ← zpow_natCast, ← zpow_mul]
  have hC : ∏ P ∈ T, c P ^ U P = ∏ P ∈ T, (c P ^ Y (πi P) / c P ^ ((q : ℤ) * Y P)) :=
    Finset.prod_congr rfl fun P hP => by rw [hU P hP, zpow_sub₀ (hc0 P hP)]
  have hne : ∏ P ∈ T, c P ^ ((q : ℤ) * Y P) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun P hP => zpow_ne_zero _ (hc0 P hP)
  rw [hC, Finset.prod_div_distrib, hA, hB, div_self hne]

end FunctionFieldLFunctionRoots
end G
end PadicSections
