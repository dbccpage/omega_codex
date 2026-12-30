import Gln.AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.CountBounds

noncomputable section

namespace PadicSections
namespace G
namespace SchmidtOrbitNorm

open AbsoluteGrothendieck.ClassGroupPTorsion

variable {X : Type}

theorem orbit_sum_invariant {τ : Equiv.Perm X} {m : ℕ} {x : X} (h : (τ ^ m) x = x) : Inv τ (nm τ m x) := by
  rw [orbitSum_eq_divisorNorm_single]; exact invariant_divisorNorm (invariant_single_of_fixed h 1)

theorem dg_nm_eq (τ : Equiv.Perm X) (m : ℕ) (x : X) : dg (nm τ m x) = m := by
  rw [orbitSum_eq_divisorNorm_single, degree_divisorNorm, zetaNorm_degree_single, mul_one]

theorem inv_nsmul {σ : Equiv.Perm X} {D : X →₀ ℤ} (h : Inv σ D) (n : ℕ) : Inv σ (n • D) := fun x => by
  simp [h x]

theorem least_dvd {τ : Equiv.Perm X} (d : ℕ) {D0 : X →₀ ℤ} (hD0 : Inv τ D0) (hd0 : dg D0 = d)
    (hmin : ∀ m : ℕ, 1 ≤ m → m < d → ¬ ∃ D : X →₀ ℤ, Inv τ D ∧ dg D = m) (hd : 1 ≤ d)
    {D : X →₀ ℤ} (hD : Inv τ D) : (d : ℤ) ∣ dg D := by
  by_contra hnd
  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
  have hr0 : 0 ≤ dg D % d := Int.emod_nonneg _ (ne_of_gt hdpos)
  have hr1 : dg D % d ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
  have hrlt : dg D % d < d := Int.emod_lt_of_pos _ hdpos
  have hinv : Inv τ (D - (dg D / d) • D0) := fun x => by
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, hD x, hD0 x]
  have hdg : dg (D - (dg D / d) • D0) = dg D % d := by
    rw [zetaNorm_degree_sub, zetaNorm_degree_zsmul, hd0, Int.emod_def]; ring
  apply hmin (dg D % d).toNat (by omega) (by omega)
  exact ⟨_, hinv, by rw [hdg]; omega⟩

end SchmidtOrbitNorm
end G
end PadicSections
