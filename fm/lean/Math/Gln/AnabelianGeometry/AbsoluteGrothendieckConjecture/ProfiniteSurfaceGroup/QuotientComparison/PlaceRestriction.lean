import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.CuspPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.FixedField

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

section
variable {k M KK : Type} [Field k] [Field M] [Algebra k M] [Field KK] [Algebra k KK] (j : M →ₐ[k] KK)
  (hj : ∀ O : Place k KK, ∃ V : Place k M, O.1.comap (j : M →+* KK) = V.1)

def cm_res (P : Place k KK) : Place k M := (hj P).choose

theorem cm_res_spec (P : Place k KK) : (cm_res j hj P).1 = P.1.comap (j : M →+* KK) := (hj P).choose_spec.symm

theorem cm_res_mem (P : Place k KK) (z : M) : z ∈ (cm_res j hj P).1 ↔ j z ∈ P.1 := by
  rw [cm_res_spec]; rfl

end

section
variable {k : Type} [Field k] {F : Type} [Group F] {U : Subgroup F} {F1 : Type} [Group F1]
  [TopologicalSpace F1] {q : U →* F1} {KK : Type} [Field KK] [Algebra k KK] {ac : F →* RingAut KK}
  {af : F1 →* RingAut KK} {M1 : Type} [Field M1] [Algebra k M1] {j1 : M1 →ₐ[k] KK}
  (HF : FixedFieldActionHypotheses k U q ac af j1)

theorem range_subtype_fixedFieldAction_fixes_algebraMap : ∀ (h : (cm_Phi HF).range) (s : k),
    (cm_Phi HF).range.subtype h (algebraMap k M1 s) = algebraMap k M1 s :=
  fun h s => range_fixedFieldAction_fixes_algebraMap HF h.1 h.2 s

def fixedFieldAutOfElement (f : F) : (cm_Phi HF).range := ⟨cm_Phi HF f, f, rfl⟩

theorem cm_r1_mv (hj1 : ∀ O : Place k KK, ∃ V : Place k M1, O.1.comap (j1 : M1 →+* KK) = V.1) (f : F)
    (P : Place k KK) :
    cm_res j1 hj1 (cm_mv HF.hk f P) = cm_mv (range_subtype_fixedFieldAction_fixes_algebraMap HF) (fixedFieldAutOfElement HF f) (cm_res j1 hj1 P) := by
  refine place_ext_of_mem_iff fun m => ?_
  simp only [cm_res_mem, cm_mv_mem]
  show ac f⁻¹ (j1 m) ∈ P.1 ↔ j1 ((cm_Phi HF f)⁻¹ m) ∈ P.1
  rw [← map_inv, cm_Phi_spec]

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
