import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

open Classical in
theorem finite_setOf_pow_eq_one (n : ℕ) (hn : 0 < n) : ({x : Cl K | x ^ n = 1}).Finite := by
  apply ((Polynomial.nthRoots n (1 : Cl K)).toFinset.finite_toSet).subset
  intro x hx
  simpa [Polynomial.mem_nthRoots hn] using hx

theorem finiteDimensional_adjRoots (l b : ℕ) (hl : 0 < l) : FiniteDimensional K (adjRoots (K := K) l b) := by
  unfold adjRoots
  have := (finite_setOf_pow_eq_one (K := K) (l ^ b) (pow_pos hl b)).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

theorem normal_fixingSubgroup_union_rootsOfUnity (E : IntermediateField K (Cl K)) [Normal K E] (n : ℕ) :
    (fixingSubgroup (GK K) ((E : Set (Cl K)) ∪ {x | x ^ n = 1})).Normal := by
  constructor
  intro g hg s
  rw [mem_fixingSubgroup_iff] at hg ⊢
  intro y hy
  have hm : s⁻¹ • y ∈ (E : Set (Cl K)) ∪ {x | x ^ n = 1} := by
    rcases hy with hy | hy
    · left
      have h := ((IntermediateField.normal_iff_forall_map_le' (K := E)).mp inferInstance s⁻¹)
      exact h ⟨y, hy, rfl⟩
    · right
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [← smul_pow', hy, smul_one]
  rw [mul_smul, mul_smul, hg _ hm, smul_inv_smul]

theorem isOpen_fixingSubgroup_union_rootsOfUnity (E : IntermediateField K (Cl K)) [FiniteDimensional K E] (l b : ℕ)
    (hl : 0 < l) :
    IsOpen ((fixingSubgroup (GK K) ((E : Set (Cl K)) ∪ {x | x ^ (l ^ b) = 1})) : Set (GK K)) := by
  have := finiteDimensional_adjRoots (K := K) l b hl
  apply Subgroup.isOpen_mono (H₁ := E.fixingSubgroup ⊓ (adjRoots (K := K) l b).fixingSubgroup)
  · intro g hg
    have h1 : g ∈ E.fixingSubgroup := hg.1
    have h2 : g ∈ (adjRoots (K := K) l b).fixingSubgroup := hg.2
    rw [IntermediateField.fixingSubgroup, mem_fixingSubgroup_iff] at h1 h2
    rw [mem_fixingSubgroup_iff]
    rintro y (hy | hy)
    · exact h1 y hy
    · exact h2 y (IntermediateField.subset_adjoin K _ hy)
  · rw [Subgroup.coe_inf]
    exact (E.fixingSubgroup_isOpen).inter (adjRoots (K := K) l b).fixingSubgroup_isOpen

end G
end PadicSections
