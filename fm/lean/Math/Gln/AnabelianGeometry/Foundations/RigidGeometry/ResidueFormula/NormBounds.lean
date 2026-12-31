import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.PointDecomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.LogarithmBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.Residues
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)
include C

theorem laurentResidue_nsmul (m : ℕ) (v : K) : C.re (m • v) = m • C.re v := by
  unfold Lr.re
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul]; rfl

theorem laurentResidue_sum {ι : Type} (s : Finset ι) (g : ι → K) : C.re (∑ i ∈ s, g i) = ∑ i ∈ s, C.re (g i) := by
  unfold Lr.re
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  simp [Finset.sum_apply]

theorem padicLog_one_eq_zero (hN3 : N3) (hQl : C.toCe.IsScaledPrimeInvertible l) : lo l (1 : K) = 0 := by
  have h := ((hN3 l K C.toCe hQl).1 1 oneUnit_one).2.2.2.2 1 oneUnit_one
  rw [mul_one] at h
  exact left_eq_add.mp h

theorem principalUnit_prod₂ {ι : Type} (s : Finset ι) (u : ι → K) (hu : ∀ q ∈ s, U1 (u q)) : U1 (∏ q ∈ s, u q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (oneUnit_one : U1 (1 : K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact oneUnit_mul₂ C _ _ (hu a (Finset.mem_insert_self a s)) (ih fun q hq => hu q (Finset.mem_insert_of_mem hq))

theorem padicLog_prod_of_principalUnit (hN3 : N3) (hQl : C.toCe.IsScaledPrimeInvertible l) {ι : Type} (s : Finset ι) (u : ι → K)
    (hu : ∀ q ∈ s, U1 (u q)) : lo l (∏ q ∈ s, u q) = ∑ q ∈ s, lo l (u q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicLog_one_eq_zero C hN3 hQl
  | insert a s ha ih =>
    have h1 := principalUnit_prod₂ C s u (fun q hq => hu q (Finset.mem_insert_of_mem hq))
    have hua := hu a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ((hN3 l K C.toCe hQl).1 _ hua).2.2.2.2 _ h1,
      ih fun q hq => hu q (Finset.mem_insert_of_mem hq)]

theorem padicLog_pow_of_principalUnit (hN3 : N3) (hQl : C.toCe.IsScaledPrimeInvertible l) (u : K) (hu : U1 u) (m : ℕ) : lo l (u ^ m) = m • lo l u := by
  induction m with
  | zero => simpa using padicLog_one_eq_zero C hN3 hQl
  | succ m ih => rw [pow_succ, ((hN3 l K C.toCe hQl).1 _ (oneUnit_pow₂ C u hu m)).2.2.2.2 _ hu, ih, succ_nsmul]

theorem norm_polarCoeff_le (v : K) (γ : PolarIndex r) : ‖po (C.co v) γ‖ ≤ ‖v‖ :=
  (C.nr v ‖v‖ (norm_nonneg _)).mp le_rfl γ.1 _

theorem norm_prime_pow_nsmul_le (n : ℕ) (t : ℂ_[l]) : ‖(l ^ n) • t‖ ≤ ((l : ℝ) ^ n)⁻¹ * ‖t‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℂ_[l], smul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, PadicSections.G.PadicExpConvergenceBall.norm_l, inv_pow]

end D
end PadicSections.G.LocalCurveModels
