import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.Decomposition
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

theorem binom_scalar (y S : ℂ) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * (y + S) ^ k = ∑ m ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((m.1.factorial : ℂ)⁻¹ * y ^ m.1) * ((m.2.factorial : ℂ)⁻¹ * S ^ m.2) := by
  rw [Commute.add_pow' (Commute.all _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
  subst hm
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Nat.cast_choose ℂ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have h1 := (m.1 + m.2).factorial_ne_zero
  have h2 := m.1.factorial_ne_zero
  have h3 := m.2.factorial_ne_zero
  field_simp

theorem fact_add_single (f : P.P →₀ ℕ) (a : P.P) (i : ℕ) (ha : f a = 0) :
    fact (f + Finsupp.single a i) = fact f * i.factorial := by
  unfold fact
  rw [Finsupp.prod_add_index_of_disjoint]
  · rw [Finsupp.prod_single_index (by simp)]
  · rw [Finset.disjoint_left]
    intro p hp hp'
    have : p = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hp')
    subst this
    exact (Finsupp.mem_support_iff.mp hp) ha

theorem mono_single' (x : P.P → ℂ) (a : P.P) (i : ℕ) : mono x (Finsupp.single a i) = x a ^ i := by
  unfold mono; rw [Finsupp.prod_single_index (by simp)]

theorem update_eq_add (f : P.P →₀ ℕ) (a : P.P) (i : ℕ) (ha : f a = 0) :
    Finsupp.update f a i = f + Finsupp.single a i := by
  ext p
  by_cases hp : p = a
  · subst hp; simp [ha]
  · simp [Finsupp.update_apply, hp]

theorem sum_pow_div_factorial_eq_sum_mono (s : Finset P.P) (x : P.P → ℂ) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * (∑ p ∈ s, x p) ^ k =
      ∑ ν ∈ s.finsuppAntidiag k, (fact ν : ℂ)⁻¹ * mono x ν := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.finsuppAntidiag_empty]
    split_ifs with hk
    · subst hk; simp [mono_zero, fact]
    · simp [hk]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, binom_scalar, Finset.finsuppAntidiag_insert ha, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_map, ih m.2, Finset.mul_sum]
      rw [← Finset.sum_attach (s.finsuppAntidiag m.2) (fun f => ((m.1.factorial : ℂ)⁻¹ * x a ^ m.1) *
        ((fact f : ℂ)⁻¹ * mono x f))]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hfa : f.val a = 0 := by
        have := (Finset.mem_finsuppAntidiag.mp f.2).2
        by_contra hne
        exact ha (this (Finsupp.mem_support_iff.mpr hne))
      show _ = (fact (Finsupp.update f.val a m.1) : ℂ)⁻¹ * mono x (Finsupp.update f.val a m.1)
      rw [update_eq_add _ _ _ hfa, fact_add_single _ _ _ hfa, mono_add, mono_single', Nat.cast_mul, mul_inv]
      ring
    · intro m hm m' hm' hmm'
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf hf'
      rw [Finset.mem_map] at hf hf'
      obtain ⟨g, -, hg⟩ := hf
      obtain ⟨g', -, hg'⟩ := hf'
      have e1 : f a = m.1 := by
        rw [← hg]; show (Finsupp.update g.val a m.1) a = m.1; simp
      have e2 : f a = m'.1 := by
        rw [← hg']; show (Finsupp.update g'.val a m'.1) a = m'.1; simp
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hm'
      apply hmm'
      ext <;> omega

end ArtinGaloisProofs.A6Flat
