import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.ZetaFunction.Counts
import Gln.AnabelianGeometry.Foundations.Curves.ZetaFunction.Roots
import Gln.AnabelianGeometry.Foundations.Curves.ZetaFunction.IntegralPolynomial

namespace PadicSections
namespace G

theorem curveZetaFunction_holds : W1ZetaLeaf := by
  intro X τ Q g h hQ hff hcls hK
  have hfix : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, 1 ≤ m → {x : X | ((τ ^ r) ^ m) x = x}.Finite :=
    fun r hr m hm => by rw [← pow_mul]; exact hff (r * m) (Nat.mul_pos hr hm)
  have hN := fun r (hr : 1 ≤ r) n => AbsoluteGrothendieck.ClassGroupPTorsion.zn X (τ ^ r) ℂ (fun _ => 1) (hfix r hr)
    (fun _ _ _ _ => by rw [mul_one]) n
  have hrec : ∀ r : ℕ, 1 ≤ r → (((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) 0).ncard : ℕ) : ℂ) = 1 ∧
      ∀ n : ℕ, (n : ℂ) * (((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) n).ncard : ℕ) : ℂ) = ∑ m ∈ Finset.Icc 1 n,
        (({x : X | (τ ^ (r * m)) x = x}.ncard : ℕ) : ℂ) * (((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) (n - m)).ncard : ℕ) : ℂ) := by
    intro r hr
    refine ⟨by rw [AbsoluteGrothendieck.ClassGroupPTorsion.invariant_effective_zero, Set.ncard_singleton, Nat.cast_one], fun n => ?_⟩
    obtain ⟨-, e⟩ := hN r hr n
    rw [finsum_mem_one_eq_ncard₂ _ (hN r hr n).1] at e
    rw [e]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    rw [finsum_mem_one_eq_ncard₂ _ (hfix r hr m hm1), finsum_mem_one_eq_ncard₂ _ (hN r hr (n - m)).1, ← pow_mul]
  have hcl : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 2 * g ≤ n + 1 →
      (((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) n).ncard : ℕ) : ℂ) * ((Q : ℂ) ^ r - 1) =
        (h r : ℂ) * (((Q : ℂ) ^ r) ^ (n + 1 - g) - 1) := fun r hr n hn => by
    have := congrArg (Int.cast : ℤ → ℂ) ((hcls r hr).2 n hn)
    push_cast at this
    exact this
  have hK1 : 1 ≤ g → (((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ 1) (2 * g - 2)).ncard : ℕ) : ℂ) * ((Q : ℂ) ^ 1 - 1) =
      (h 1 : ℂ) * (((Q : ℂ) ^ 1) ^ (g - 1) - 1) + ((Q : ℂ) ^ 1) ^ g - ((Q : ℂ) ^ 1) ^ (g - 1) := fun hg => by
    have := congrArg (Int.cast : ℤ → ℂ) (hK hg 1 le_rfl)
    push_cast at this
    simpa only [one_mul, pow_one] using this
  obtain ⟨s, hcard, hprod, hS, hh, f, hf⟩ := exists_zeta_reciprocal_roots_of_counts (K := ℂ) Q hQ g
    (fun r n => (AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) n).ncard) (fun m => (({x : X | (τ ^ m) x = x}.ncard : ℕ) : ℂ))
    (fun r => (h r : ℂ)) hrec hcl hK1
  obtain ⟨P, hPm, hPd, hPr⟩ := exists_monic_int_poly_with_roots s f hf
  refine ⟨P, hPm, by rw [hPd, hcard], ?_, fun j hj => ⟨?_, ?_⟩⟩
  · rw [hPr, hprod]; push_cast; rfl
  · rw [hPr]; exact hS j hj
  · rw [hPr]; exact hh j hj

end G
end PadicSections
