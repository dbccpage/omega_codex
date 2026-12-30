import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DegreesAndAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.OrderAtAffinePlaces

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem dist_pt (V : B.HPlace K F) (h2 : (2 : K) ≠ 0) {z : F} {b : K}
    (h1 : V.1.valuation (z - algebraMap K F b) < 1)
    (h1' : V.1.valuation (z - algebraMap K F (-b)) < 1) : b = 0 := by
  have e : algebraMap K F (b + b) = (z - algebraMap K F (-b)) - (z - algebraMap K F b) := by
    rw [map_add, map_neg]; ring
  have h3 : V.1.valuation (algebraMap K F (b + b)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1' h1)
  have h4 := const_eq_zero V h3
  rw [← two_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left h2

open Classical in
theorem fibre_div (hD1 : ∀ V : B.HPlace K F, V.deg = 1) [IsAlgClosed K]
    (P : B.HPlace K F → K → Prop) (z : F) (c : K)
    (hEx : ∀ b : K, b ^ 2 = c → ∃ V, P V b)
    (hUq : ∀ V V' b, P V b → P V' b → V = V')
    (hOn : ∀ V b, P V b → b ^ 2 = c)
    (hDist : ∀ V b, P V b → P V (-b) → b = 0)
    (hUnr : ∀ V b t, P V b → b ≠ 0 → B.IsUnif V t → V.1.valuation z = V.1.valuation t)
    (hRam : ∀ V t, P V 0 → B.IsUnif V t → V.1.valuation z = V.1.valuation t ^ 2) :
    ∃ Z : B.HDiv K F, B.HDiv.deg Z = 2 ∧ (∀ V, (¬ ∃ b, P V b) → Z V = 0) ∧
      ∀ V b t, P V b → B.IsUnif V t → V.1.valuation z = V.1.valuation t ^ Z V := by
  by_cases hc : c = 0
  · subst hc
    obtain ⟨V0, hV0⟩ := hEx 0 (by ring)
    refine ⟨Finsupp.single V0 2, deg_single hD1 _ _, fun V hV => ?_, fun V b t hV ht => ?_⟩
    · rw [Finsupp.single_apply, if_neg (fun (e : V0 = V) => hV ⟨0, e ▸ hV0⟩)]
    · have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hOn V b hV)
      subst hb
      rw [hUq V V0 0 hV hV0] at ht ⊢
      rw [Finsupp.single_eq_same, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact hRam V0 t hV0 ht
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
    have hb0 : b ≠ 0 := by rintro rfl; exact hc (by rw [← hb]; ring)
    obtain ⟨V1, hV1⟩ := hEx b hb
    obtain ⟨V2, hV2⟩ := hEx (-b) (by rw [← hb]; ring)
    have h12 : V1 ≠ V2 := by
      intro e; rw [← e] at hV2; exact hb0 (hDist V1 b hV1 hV2)
    refine ⟨Finsupp.single V1 1 + Finsupp.single V2 1, ?_, fun V hV => ?_, fun V b' t hV ht => ?_⟩
    · rw [deg_add, deg_single hD1, deg_single hD1]; rfl
    · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
        if_neg (fun (e : V1 = V) => hV ⟨b, e ▸ hV1⟩), if_neg (fun (e : V2 = V) => hV ⟨-b, e ▸ hV2⟩), add_zero]
    · have hb' := hOn V b' hV
      have hb'0 : b' ≠ 0 := by rintro rfl; exact hc (by rw [← hb']; ring)
      rw [hUnr V b' t hV hb'0 ht]
      have hsq : (b' - b) * (b' + b) = 0 := by linear_combination hb' - hb
      rcases mul_eq_zero.1 hsq with e | e
      · have e' : b' = b := sub_eq_zero.1 e
        subst e'
        rw [hUq V V1 b' hV hV1, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, if_neg (fun e => h12 e.symm), add_zero, zpow_one]
      · have e' : b' = -b := eq_neg_of_add_eq_zero_left e
        subst e'
        rw [hUq V V2 _ hV hV2, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, if_neg h12, zero_add, zpow_one]

end HyperellipticPrincipalDivisors
end K
end PadicSections
