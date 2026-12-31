import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.FlowHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open Finset Polynomial
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem x2_root_bd (d : ℕ) (b : ℕ → CC) (w : CC) (r : ℝ) (hr : 0 ≤ r)
    (h : w ^ d + ∑ i ∈ range d, b i * w ^ i = 0) (hb : ∀ i < d, ‖b i‖ ≤ r ^ (d - i)) : ‖w‖ ≤ r := by
  by_contra hw
  push Not at hw
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at h
  have hne : (range d).Nonempty := nonempty_range_iff.mpr hd.ne'
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne (fun i => b i * w ^ i)
  rw [mem_range] at hi
  have he : w ^ d = -∑ i ∈ range d, b i * w ^ i := eq_neg_of_add_eq_zero_left h
  have h1 : ‖w ^ d‖ ≤ ‖b i * w ^ i‖ := by rw [he, norm_neg]; exact hle
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt hr hw
  have h2 : ‖b i * w ^ i‖ < ‖w‖ ^ d := by
    rw [norm_mul, norm_pow]
    calc ‖b i‖ * ‖w‖ ^ i ≤ r ^ (d - i) * ‖w‖ ^ i := by gcongr; exact hb i hi
      _ < ‖w‖ ^ (d - i) * ‖w‖ ^ i := by
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hw hr (by omega)) (by positivity)
      _ = ‖w‖ ^ d := by rw [← pow_add, Nat.sub_add_cancel hi.le]
  rw [norm_pow] at h1
  linarith

theorem x2_prod_le (R : ℝ) (hR : 0 ≤ R) (s : Multiset CC) (hs : ∀ a ∈ s, ‖a‖ ≤ R) :
    ‖s.prod‖ ≤ R ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm (R ^ _)]
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s)) (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      (norm_nonneg _) hR

theorem x2_esymm_le (R : ℝ) (hR : 0 ≤ R) (s : Multiset CC) (hs : ∀ a ∈ s, ‖a‖ ≤ R) (m : ℕ) :
    ‖s.esymm m‖ ≤ R ^ m := by
  unfold Multiset.esymm
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_multiset_sum_le (s.powersetCard m)
    (f := fun u : Multiset CC => u.prod)
  by_cases h0 : s.powersetCard m = 0
  · rw [h0]; simp; positivity
  have him := hi h0
  rw [Multiset.mem_powersetCard] at him
  refine hle.trans ?_
  rw [← him.2]
  exact x2_prod_le R hR i fun a ha => hs a (Multiset.mem_of_le him.1 ha)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
