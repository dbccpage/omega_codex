import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.PointClass
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6eF
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem coeff_pow_neg_eq_zero_and_constCoeff_pow {U : K} {i : Fin (r + 1)} (hU : ∀ m, m < 0 → L.co U i m = 0) (n : ℕ) :
    (∀ m, m < 0 → L.co (U ^ n) i m = 0) ∧ L.co (U ^ n) i 0 = L.co U i 0 ^ n := by
  induction n with
  | zero =>
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [pow_zero, laurentCoeff_one₂, if_neg hm.ne]
    · rw [pow_zero, pow_zero, laurentCoeff_one₂, if_pos rfl]
  | succ n ih =>
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [pow_succ]; exact co_mul_neg L i ih.1 hU m hm
    · rw [pow_succ, pow_succ, ← ih.2]
      have := co_mul_nn L i ih.1 hU 0
      simpa using this

theorem val_units_zpow_natCast (U : Kˣ) (n : ℕ) : (((U ^ (n : ℤ) : Kˣ)) : K) = (U : K) ^ n := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem coeff_substitution_neg_eq_zero_and_constCoeff_le (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hz : ∀ x d m, HasSum (fun n : ℤ => L.co x (π d) n * L.co ((U ^ n : Kˣ) : K) d m) (L.co (ζ x) d m))
    {i : Fin (r + 1)} (hU : ∀ m, m < 0 → L.co (U : K) i m = 0) (h0 : ‖L.co (U : K) i 0‖ < 1)
    {x : K} (hx : ∀ n, n < 0 → L.co x (π i) n = 0) (hb : ∀ n, ‖L.co x (π i) n‖ ≤ 1) :
    (∀ m, m < 0 → L.co (ζ x) i m = 0) ∧ ‖L.co (ζ x) i 0 - L.co x (π i) 0‖ ≤ ‖L.co (U : K) i 0‖ := by
  refine ⟨fun m hm => ?_, ?_⟩
  · refine (hz x i m).unique ?_
    convert (hasSum_zero : HasSum (fun _ : ℤ => (0 : S)) 0) using 1
    funext n
    rcases lt_or_ge n 0 with hn | hn
    · rw [hx n hn, zero_mul]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [val_units_zpow_natCast, (coeff_pow_neg_eq_zero_and_constCoeff_pow L hU k).1 m hm, mul_zero]
  · have h1 := (hz x i 0).sub (hasSum_ite_eq (0 : ℤ) (L.co x (π i) 0))
    refine norm_le_of_hasSum_of_forall_le₂ (norm_nonneg _) h1 (fun n => ?_)
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [hx n hn, zero_mul, if_neg hn.ne, sub_zero, norm_zero]; exact norm_nonneg _
    · subst hn
      rw [if_pos rfl, zpow_zero, Units.val_one, laurentCoeff_one₂, if_pos rfl, mul_one, sub_self, norm_zero]
      exact norm_nonneg _
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
      have hk : k ≠ 0 := by rintro rfl; exact lt_irrefl _ hn
      rw [if_neg hn.ne', sub_zero, val_units_zpow_natCast, (coeff_pow_neg_eq_zero_and_constCoeff_pow L hU k).2, norm_mul, norm_pow]
      calc ‖L.co x (π i) k‖ * ‖L.co (U : K) i 0‖ ^ k ≤ 1 * ‖L.co (U : K) i 0‖ ^ k :=
            mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖L.co (U : K) i 0‖ := by rw [one_mul]; exact pow_le_of_le_one (norm_nonneg _) h0.le hk

end O6eF
end PadicSections.G.LocalCurveModels
