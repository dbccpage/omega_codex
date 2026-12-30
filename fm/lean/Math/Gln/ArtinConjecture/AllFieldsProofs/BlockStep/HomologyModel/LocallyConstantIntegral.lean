import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {Λ G : Type} [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [IsTopologicalGroup G] [TotallyDisconnectedSpace G]

include p in
theorem isLetter_cast (l : LocallyConstant G ℤ) : CyclicPatchedModules.IsLetter fun g => (l g : Λ) := by
  haveI : CompactSpace G := IsFiniteZpModule.compactSpace (p := p)
  obtain ⟨U, hU⟩ := Iwasawa.Integral.exists_inv l
  let c : G ⧸ U.toSubgroup → Λ := fun q => (l q.out : Λ)
  have e : (fun g => (l g : Λ)) = fun g : G => c (g : G ⧸ U.toSubgroup) :=
    funext fun g => by
      show (l g : Λ) = (l (g : G ⧸ U.toSubgroup).out : Λ)
      rw [hU g _ (QuotientGroup.out_eq' _).symm]
  rw [e]
  exact CyclicPatchedModules.LetterLinearForms.step c

include p in
theorem integ_cast (μ : Iwasawa Λ G) (l : LocallyConstant G ℤ) :
    haveI : CompactSpace G := IsFiniteZpModule.compactSpace (p := p)
    CyclicPatchedModules.integ μ (fun g => (l g : Λ)) = Iwasawa.integral μ l := by
  haveI : CompactSpace G := IsFiniteZpModule.compactSpace (p := p)
  obtain ⟨U, hU⟩ := Iwasawa.Integral.exists_inv l
  let c : G ⧸ U.toSubgroup → Λ := fun q => (l q.out : Λ)
  have e : (fun g => (l g : Λ)) = ⇑(CyclicPatchedModules.MeasureSequences.stepFn (p := p) U c) :=
    funext fun g => by
      show (l g : Λ) = (l (g : G ⧸ U.toSubgroup).out : Λ)
      rw [hU g _ (QuotientGroup.out_eq' _).symm]
  rw [e, CyclicPatchedModules.MeasureSequences.integ_stepFn, Iwasawa.integral_eq hU]
  induction Iwasawa.proj U μ using Iwasawa.Level.induction with
  | single g a => rw [CyclicPatchedModules.LetterLinearForms.riemannSum_single₂, Iwasawa.Integral.lev_single', mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end ArtinAllFieldsProofs.StageRingChange
