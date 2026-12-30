import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section M
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)
theorem laurentMonomial_mul (m m' : Fin (r + 1) → ℤ) :
    DiscMonomial₃ L m * DiscMonomial₃ L m' = DiscMonomial₃ L (m + m') := by
  apply laurent_eq_of_coeff_eq L; funext j n
  rw [coeff_mul_discMonomial, coeff_discMonomial₄, coeff_discMonomial₄]
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | omega
theorem laurentMonomial_zero₂ : DiscMonomial₃ L 0 = 1 := by
  apply laurent_eq_of_coeff_eq L; funext j n
  rw [coeff_discMonomial₄, laurent_coeff_one]
  simp only [Pi.zero_apply, Pi.single_apply]
theorem prod_laurentMonomial {ι : Type} (s : Finset ι) (m : ι → Fin (r + 1) → ℤ) :
    ∏ i ∈ s, DiscMonomial₃ L (m i) = DiscMonomial₃ L (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, laurentMonomial_zero₂]
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, laurentMonomial_mul]
theorem laurentMonomial_pow (m : Fin (r + 1) → ℤ) (N : ℕ) : DiscMonomial₃ L m ^ N = DiscMonomial₃ L (N • m) := by
  induction N with
  | zero => rw [pow_zero, zero_smul, laurentMonomial_zero₂]
  | succ N ih => rw [pow_succ, ih, laurentMonomial_mul, succ_nsmul]
end M
section T
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
  (T : Subring S) (hT : IsClosed (T : Set S))
theorem laurentMonomial_mem_subring (m : Fin (r + 1) → ℤ) : DiscMonomial₃ C.toLr m ∈ CoeffSubringSeries C T hT := by
  intro j n
  show C.toLr.co _ j n ∈ T
  rw [coeff_discMonomial₄]; simp only [Pi.single_apply]; split_ifs
  · exact T.one_mem
  · exact T.zero_mem
theorem exists_inv_mem_subring_of_norm_sub_one_lt {z : K} (hz : z ∈ CoeffSubringSeries C T hT) (h1 : ‖z - 1‖ < 1) :
    ∃ z' ∈ CoeffSubringSeries C T hT, z * z' = 1 ∧ ‖z'‖ ≤ 1 := by
  have hK : IsCompleteUltrametricRing K := ⟨C.um.1, C.um.2.1, C.um.2.2.1⟩
  have hU := isCompleteUltrametricRing_subring_of_isClosed hK (CoeffSubringSeries C T hT) (isClosed_coeffSubringSeries C T hT)
  obtain ⟨y, hy, hyn⟩ := exists_inv_one_add_norm_le_one hU (⟨z - 1, sub_mem hz (one_mem _)⟩ : CoeffSubringSeries C T hT) h1
  refine ⟨y.1, y.2, ?_, hyn⟩
  have := congrArg Subtype.val hy
  simpa using this
end T
end PadicSections.G.LocalCurveModels.Q
