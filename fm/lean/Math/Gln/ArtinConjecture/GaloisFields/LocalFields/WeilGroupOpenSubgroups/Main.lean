import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.DerivedChain
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

theorem clause1 (hL : LLC) (x : LF) (J : ℕ) :
    {H : Subgroup x.W | IsOpen (H : Set x.W) ∧ 0 < H.index ∧ H.index ≤ J}.Finite := by
  have hN := normal_finite (x := x) hL J.factorial
  refine (hN.biUnion (t := fun N => {H : Subgroup x.W | N ≤ H}) fun N hNm => ?_).subset ?_
  · obtain ⟨hn, -, hi, -⟩ := hNm
    have : N.FiniteIndex := ⟨hi.ne'⟩
    have : Finite (x.W ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have := subgroups_finite (G := x.W ⧸ N)
    refine Set.Finite.of_finite_image (f := fun H => H.map (QuotientGroup.mk' N)) (Set.toFinite _) ?_
    intro H hH H' hH' h
    have h1 := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
    simp only [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h1
    rwa [sup_eq_left.2 hH, sup_eq_left.2 hH'] at h1
  · rintro H ⟨hH, hi, hJ⟩
    rw [Set.mem_iUnion₂]
    refine ⟨H.normalCore, ⟨Subgroup.normalCore_normal H, ?_, ?_, ?_⟩, H.normalCore_le⟩
    · obtain ⟨M, hMf, hMg, hMH⟩ := galois_le hL hH hi
      have := hMg
      exact Subgroup.isOpen_mono ((Subgroup.normal_le_normalCore).2 hMH) (isOpen_Fx₂ M)
    · have : H.FiniteIndex := ⟨hi.ne'⟩
      exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    · exact (index_normalCore_le H hi).trans (Nat.factorial_le hJ)

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex

theorem ArtinGalois.WeilRepBoundedConductorFiniteness.nFinSub_holds : ArtinGalois.WeilRepBoundedConductorFiniteness.NFinSub := by
  unfold ArtinGalois.WeilRepBoundedConductorFiniteness.NFinSub ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub
  intro hL _ x J
  exact ⟨ArtinGaloisProofs.OpenSubgroupsBoundedIndex.clause1 hL x J, fun H hH hi => ArtinGaloisProofs.OpenSubgroupsBoundedIndex.clause2 hL H hH hi⟩
