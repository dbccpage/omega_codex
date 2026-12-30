import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.ClosedCyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.TwoRamifiedCusps
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {F1 : Subgroup F}

theorem sub_cyc (z w : F1) : w ∈ Cyc z ↔ (w : F) ∈ Cyc (z : F) := by
  have h2 : Subtype.val '' (Subgroup.zpowers z : Set F1) = (Subgroup.zpowers (z : F) : Set F) := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simp⟩
    · intro hv
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      exact ⟨z ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, by simp⟩
  have h1 : ((Cyc z : Subgroup F1) : Set F1) =
      Subtype.val ⁻¹' closure (Subtype.val '' (Subgroup.zpowers z : Set F1)) := by
    rw [Cyc, Subgroup.topologicalClosure_coe]
    exact Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image _
  rw [← SetLike.mem_coe, h1, h2, Set.mem_preimage, ← Subgroup.topologicalClosure_coe]
  rfl

theorem cyc_inf_comap_subtype_eq {U : Subgroup F} (a b : F1) (h : Cyc (a : F) ⊓ U = Cyc (b : F)) :
    Cyc a ⊓ U.comap F1.subtype = Cyc b := by
  ext w
  rw [Subgroup.mem_inf, sub_cyc, sub_cyc, Subgroup.mem_comap, ← h, Subgroup.mem_inf]
  rfl

theorem sub_inf' {U : Subgroup F} (a b : F1) (h : Cyc (b : F) = Cyc (a : F) ⊓ U) :
    Cyc b = Cyc a ⊓ U.comap F1.subtype := (cyc_inf_comap_subtype_eq a b h.symm).symm

def comapSubtypeMulEquiv {U : Subgroup F} (hUF : U ≤ F1) : U.comap F1.subtype ≃* U where
  toFun u := ⟨(u : F1), u.2⟩
  invFun v := ⟨⟨v, hUF v.2⟩, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_comapSubtypeMulEquiv {U : Subgroup F} (hUF : U ≤ F1) : Continuous (comapSubtypeMulEquiv hUF) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem iso_cont' {U : Subgroup F} (hUF : U ≤ F1) : Continuous (comapSubtypeMulEquiv hUF).symm :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _
end

theorem mark_iso {G1 G2 : Type} [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1]
    [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2] (e : G1 ≃* G2) (he : Continuous e)
    (he' : Continuous e.symm) {g n : ℕ} {α β : Fin g → G1} {y : Fin n → G1}
    (hM : MarkSys p α β y) : MarkSys p (fun j => e (α j)) (fun j => e (β j)) (fun j => e (y j)) := by
  refine ⟨hM.1, hM.2.1, ?_, fun P _ _ hP a b ξ hr => ?_⟩
  · have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂ e.toMonoidHom α β y
    rw [hM.2.2.1, map_one] at this
    exact this.symm
  obtain ⟨t, ⟨htl, hta, htb, hty⟩, hu⟩ := hM.2.2.2 P hP a b ξ hr
  refine ⟨t.comp e.symm.toMonoidHom, ⟨htl.comp_continuous he', fun j => ?_, fun j => ?_, fun j => ?_⟩,
    fun t' ⟨ht'l, ht'a, ht'b, ht'y⟩ => ?_⟩
  · simp [hta]
  · simp [htb]
  · simp [hty]
  · have h1 := hu (t'.comp e.toMonoidHom) ⟨ht'l.comp_continuous he, fun j => by simpa using ht'a j,
      fun j => by simpa using ht'b j, fun j => by simpa using ht'y j⟩
    ext z
    have := DFunLike.congr_fun h1 (e.symm z)
    simpa using this

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
