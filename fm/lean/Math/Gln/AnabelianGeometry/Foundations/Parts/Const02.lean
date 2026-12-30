import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Const
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.SpecialisationIndependent
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Nullstellensatz

noncomputable section

namespace PadicSections
namespace G

open TensorProduct

section
variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L] [Algebra k L] [Field F]
  [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]

theorem tensorSpecialisation_eq_sum (R : Subalgebra k Om) (φ : R →ₐ[k] k) (t : R ⊗[k] L)
    (s : Finset (Module.Basis.ofVectorSpaceIndex k L))
    (hs : ((TensorBaseChangeBasis R).repr t).support ⊆ s) :
    TensorSpecialisation φ t = ∑ j ∈ s,
      φ ((TensorBaseChangeBasis R).repr t j) • (Module.Basis.ofVectorSpace k L j) := by
  rw [tensorSpecialisation_expand]
  apply Finset.sum_subset hs
  intro j _ hj
  rw [Finsupp.notMem_support_iff.1 hj, map_zero, zero_smul]

theorem tensorMulMap_eq_sum (R : Subalgebra k Om) (t : R ⊗[k] L)
    (s : Finset (Module.Basis.ofVectorSpaceIndex k L))
    (hs : ((TensorBaseChangeBasis R).repr t).support ⊆ s) :
    TensorMulMap (F := F) R t = ∑ j ∈ s,
      ((TensorBaseChangeBasis R).repr t j : Om) • algebraMap L F (Module.Basis.ofVectorSpace k L j) := by
  rw [tensorMulMap_expand]
  apply Finset.sum_subset hs
  intro j _ hj
  rw [Finsupp.notMem_support_iff.1 hj]
  simp

end

end G
end PadicSections

namespace PadicSections
namespace G

open TensorProduct

theorem exists_specialisation_linearIndependent {k Om L F : Type} [Field k] [IsAlgClosed k] [Field Om]
    [Algebra k Om] [Field L] [Algebra k L] [Field F]
    [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]
    (R0 : Subalgebra k Om) (A0 : Finset Om) (hR0 : R0 ≤ Algebra.adjoin k (A0 : Set Om))
    {d : ℕ} (t : Fin d → R0 ⊗[k] L)
    (hind : LinearIndependent Om (fun i => TensorMulMap (F := F) R0 (t i)))
    (tq : R0 ⊗[k] L) (hq0 : tq ≠ 0) :
    ∃ φ : R0 →ₐ[k] k,
      LinearIndependent k (fun i => TensorSpecialisation φ (t i)) ∧
        TensorSpecialisation φ tq ≠ 0 := by
  classical
  set bT := TensorBaseChangeBasis (L := L) R0
  set β := Module.Basis.ofVectorSpace k L
  obtain ⟨g, hg⟩ := exists_linearMap_dual_of_linearIndependent _ hind
  set s : Finset (Module.Basis.ofVectorSpaceIndex k L) :=
    Finset.univ.biUnion (fun i => (bT.repr (t i)).support)
  have hs : ∀ i, (bT.repr (t i)).support ⊆ s := fun i =>
    Finset.subset_biUnion_of_mem (fun i => (bT.repr (t i)).support) (Finset.mem_univ i)
  set B : Module.Basis.ofVectorSpaceIndex k L → Fin d → Om :=
    fun j i' => g (algebraMap L F (β j)) i'
  have hid : ∀ i i', ∑ j ∈ s, (bT.repr (t i) j : Om) * B j i' = if i = i' then 1 else 0 := by
    intro i i'
    rw [← hg i i', tensorMulMap_eq_sum R0 (t i) s (hs i), map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hrq : bT.repr tq ≠ 0 := fun h => hq0 (bT.repr.map_eq_zero_iff.1 h)
  obtain ⟨j0, hj0⟩ := Finsupp.ne_iff.1 hrq
  have hc0 : ((bT.repr tq j0 : R0) : Om) ≠ 0 := fun h => hj0 (Subtype.ext h)
  set A : Finset Om := A0 ∪ ((s ×ˢ (Finset.univ : Finset (Fin d))).image (fun p => B p.1 p.2)) ∪
    {((bT.repr tq j0 : R0) : Om)⁻¹}
  have hR : R0 ≤ Algebra.adjoin k (A : Set Om) := hR0.trans (Algebra.adjoin_mono (by
    intro x hx; simp only [A, Finset.coe_union]; exact Or.inl (Or.inl hx)))
  obtain ⟨φ'⟩ := nonempty_algHom_adjoin_finset_of_isAlgClosed k Om A
  set φ := φ'.comp (Subalgebra.inclusion hR)
  have hBm : ∀ j ∈ s, ∀ i', B j i' ∈ Algebra.adjoin k (A : Set Om) := fun j hj i' =>
    Algebra.subset_adjoin (by
      simp only [A, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      exact Or.inl (Or.inr ⟨(j, i'), by simp [hj], rfl⟩))
  set Bm : Module.Basis.ofVectorSpaceIndex k L → Fin d → Algebra.adjoin k (A : Set Om) :=
    fun j i' => if h : j ∈ s then ⟨B j i', hBm j h i'⟩ else 0
  have hidR : ∀ i i', ∑ j ∈ s, Subalgebra.inclusion hR (bT.repr (t i) j) * Bm j i' =
      if i = i' then 1 else 0 := by
    intro i i'
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have e : ((if i = i' then 1 else 0 : Algebra.adjoin k (A : Set Om)) : Om) =
        if i = i' then 1 else 0 := by split_ifs <;> simp
    rw [e, ← hid i i']
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Bm, hj]
  have hidk : ∀ i i', ∑ j ∈ s, φ (bT.repr (t i) j) * φ' (Bm j i') =
      if i = i' then 1 else 0 := by
    intro i i'
    have := congrArg φ' (hidR i i')
    rw [map_sum] at this
    simp only [map_mul] at this
    refine this.trans ?_
    split_ifs <;> simp
  refine ⟨φ, ?_, ?_⟩
  · have hrows := linearIndependent_specialised_rows (L := L) s (fun i j => φ (bT.repr (t i) j))
      (fun j i' => φ' (Bm j i')) hidk β β.linearIndependent
    convert hrows using 1
    funext i
    exact tensorSpecialisation_eq_sum R0 φ (t i) s (hs i)
  · intro h0
    rw [tensorSpecialisation_expand] at h0
    have hz := (linearIndependent_iff'.1 β.linearIndependent) _ _ h0 j0
      (Finsupp.mem_support_iff.2 hj0)
    have hA : ((bT.repr tq j0 : R0) : Om)⁻¹ ∈ Algebra.adjoin k (A : Set Om) :=
      Algebra.subset_adjoin (by simp [A])
    have h1 : Subalgebra.inclusion hR (bT.repr tq j0) * ⟨_, hA⟩ = 1 := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, Subalgebra.coe_one]
      exact mul_inv_cancel₀ hc0
    have h2 := congrArg φ' h1
    rw [map_mul, map_one] at h2
    have h3 : φ (bT.repr tq j0) = φ' (Subalgebra.inclusion hR (bT.repr tq j0)) := rfl
    rw [← h3, hz, zero_mul] at h2
    exact zero_ne_one h2

end G
end PadicSections
