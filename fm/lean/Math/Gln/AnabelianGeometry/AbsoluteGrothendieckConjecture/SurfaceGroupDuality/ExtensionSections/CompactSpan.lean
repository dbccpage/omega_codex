import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.Part01

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open Topology Filter
noncomputable section
variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [NonarchimedeanAddGroup R]

theorem totallyBounded_addSubgroup_closure_of_isCompact (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] (S : Set R) (hS : IsCompact S) : TotallyBounded (AddSubgroup.closure S : Set R) := by
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero]
  intro W hW
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  obtain ⟨t, htf, hSt⟩ := totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp hS.totallyBounded
    (U : Set R) (U.isOpen.mem_nhds U.zero_mem)
  set U' : AddSubgroup R := U.toAddSubgroup with hU'
  set q : R →+ R ⧸ U' := QuotientAddGroup.mk' U' with hq
  set F : AddSubgroup (R ⧸ U') := AddSubgroup.closure (q '' t) with hF
  have htor : F ≤ AddCommGroup.torsion (R ⧸ U') := by
    rw [hF, AddSubgroup.closure_le]
    rintro _ ⟨y, -, rfl⟩
    obtain ⟨k, hk⟩ := ((tend_pow p y).eventually (U.isOpen.mem_nhds U.zero_mem)).exists
    rw [SetLike.mem_coe, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, ?_⟩
    rw [← map_nsmul, nsmul_eq_mul]
    exact (QuotientAddGroup.eq_zero_iff _).2 hk
  have hfg : AddGroup.FG F :=
    (AddGroup.fg_iff_addSubgroup_fg F).mpr ⟨(htf.image q).toFinset, by simp [hF]⟩
  have hfin : Finite F := AddCommGroup.finite_of_fg_isAddTorsion F fun x => by
    have hx := htor x.2
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
    obtain ⟨m, hm, hmx⟩ := hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, Subtype.ext (by simpa using hmx)⟩
  refine ⟨(fun z : R ⧸ U' => (Quotient.out z : R)) '' (F : Set (R ⧸ U')),
    (Set.finite_coe_iff.mp hfin).image _, ?_⟩
  intro x hx
  have hxF : q x ∈ F := by
    have hle : AddSubgroup.closure S ≤ F.comap q := by
      rw [AddSubgroup.closure_le]
      intro s hs
      obtain ⟨y, hy, u, hu, rfl⟩ : ∃ y ∈ t, ∃ u ∈ (U : Set R), y +ᵥ u = s := by
        simpa [Set.mem_iUnion, Set.mem_vadd_set, Set.mem_vadd] using hSt hs
      show q (y +ᵥ u) ∈ F
      have : q (y +ᵥ u) = q y := by
        rw [vadd_eq_add, map_add, show q u = 0 from (QuotientAddGroup.eq_zero_iff u).2 hu, add_zero]
      rw [this]
      exact AddSubgroup.subset_closure ⟨y, hy, rfl⟩
    exact hle hx
  refine Set.mem_biUnion ⟨q x, hxF, rfl⟩ ?_
  have h : ((Quotient.out (q x) : R) : R ⧸ U') = (x : R ⧸ U') := QuotientAddGroup.out_eq' (q x)
  refine Set.mem_vadd_set.2 ⟨-(Quotient.out (q x) : R) + x, ?_, by rw [vadd_eq_add, add_neg_cancel_left]⟩
  exact hU (QuotientAddGroup.eq.1 h)

theorem isCompact_topologicalClosure_addSubgroupClosure (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] [CompleteSpace R] (S : Set R) (hS : IsCompact S) :
    IsCompact ((AddSubgroup.closure S).topologicalClosure : Set R) := by
  rw [AddSubgroup.topologicalClosure_coe]
  exact (totallyBounded_addSubgroup_closure_of_isCompact p S hS).closure.isCompact_of_isClosed isClosed_closure

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
