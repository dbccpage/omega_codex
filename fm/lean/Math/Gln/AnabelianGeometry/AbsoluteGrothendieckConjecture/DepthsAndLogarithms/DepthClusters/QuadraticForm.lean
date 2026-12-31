import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements

namespace AbsoluteGrothendieck.ConfigurationProductFibres.TA

def jointMembershipWeight {ι : Type} [Fintype ι] {m : ℕ} (I : ι → Finset (Fin m)) (a : ι → ℝ) (i j : Fin m) : ℝ :=
  ∑ k, if i ∈ I k ∧ j ∈ I k then a k else 0

theorem sum_mul_sum_eq_sum_sum_ite_mem {m : ℕ} (S : Finset (Fin m)) (u u' : Fin m → ℝ) :
    (∑ i ∈ S, u i) * ∑ j ∈ S, u' j = ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then u i * u' j else 0 := by
  rw [Finset.sum_mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : Finset.univ.filter (· ∈ S) = S := by ext; simp
  rw [h1]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S), ∑ j, (if i ∈ S ∧ j ∈ S then u i * u' j else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
      simp only [Finset.mem_filter] at hi; simp [hi.2]
  have h3 : Finset.univ.filter (fun i => ¬ i ∈ S) = Finset.univ.filter (fun i => i ∉ S) := rfl
  rw [h3, h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S), h1]
  have h4 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ S), (if i ∈ S ∧ j ∈ S then u i * u' j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      simp only [Finset.mem_filter] at hj; simp [hj.2]
  rw [h4, add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]

theorem sum_mul_sum_mul_sum_eq_jointMembershipWeight {ι : Type} [Fintype ι] {m : ℕ} (I : ι → Finset (Fin m)) (a : ι → ℝ) (u u' : Fin m → ℝ) :
    ∑ k, a k * ((∑ i ∈ I k, u i) * ∑ j ∈ I k, u' j) = ∑ i, ∑ j, u i * u' j * jointMembershipWeight I a i j := by
  unfold jointMembershipWeight
  simp_rw [sum_mul_sum_eq_sum_sum_ite_mem, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

end AbsoluteGrothendieck.ConfigurationProductFibres.TA
