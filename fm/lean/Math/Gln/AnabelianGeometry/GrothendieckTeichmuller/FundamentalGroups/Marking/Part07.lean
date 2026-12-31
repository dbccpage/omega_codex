import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Part15

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
open Polynomial

theorem ringMapsConjugate_of_valuationTransitivity (a3 : GaloisActionOnCovers.FixedFieldValuationFact3) (g1 : GaloisActionOnCovers.FixedElementQuotientFact1) (g2 : GaloisActionOnCovers.FixedElementQuotientFact2) (t1 : GaloisActionOnCovers.TransitivityLemmaFirst) (t2 : GaloisActionOnCovers.TransitivityLemmaSecond) :
    RingMapsConjugate := by
  intro j L L1 H H1 e0
  have e : L1 tt = L tt := e0.symm
  have hu : tt ∈ GaloisActionOnCovers.ringHomDomainSubring :=
    isIntegral_algebraMap (x := (⟨tt, Algebra.subset_adjoin (Set.mem_singleton tt)⟩ :
      Algebra.adjoin ℚ ({tt} : Set RatFuncClosure₂)))
  have hk' : aeval tt (X : Qb[X]) = tt := aeval_X tt
  haveI : CompactSpace GeometricGaloisGroup₂ := t1
  have lc : ∀ w : RatFuncClosure₂, IsLocallyConstant fun a : GeometricGaloisGroup₂ => a.1 w := fun w =>
    (GaloisActionOnCovers.isLocallyConstant_galois_apply₂ w).comp_continuous continuous_subtype_val
  have cl : IsClosed (MulAction.stabilizer GeometricGaloisGroup₂ tt : Set GeometricGaloisGroup₂) := (lc tt).isClosed_fiber tt
  haveI : CompactSpace (MulAction.stabilizer GeometricGaloisGroup₂ tt) := isCompact_iff_compactSpace.1 cl.isCompact
  haveI : IsInvariantSubring (MulAction.stabilizer GeometricGaloisGroup₂ tt) GaloisActionOnCovers.ringHomDomainSubring :=
    ⟨fun g x hx => a3 g.1.1 x hx⟩
  obtain ⟨g, hg⟩ := GaloisActionOnCovers.exists_smul_forall_eq_of_agree_on_invariants (G := MulAction.stabilizer GeometricGaloisGroup₂ tt) (GaloisActionOnCovers.domainSubringHom H)
    (GaloisActionOnCovers.domainSubringHom H1)
    (fun x hx => by
      obtain ⟨q, hq⟩ := g2 X tt x hk' (g1 X tt x hk' fun g hg =>
        congrArg Subtype.val (hx ⟨g, hg⟩)) x.2
      have := (GaloisActionOnCovers.aeval_mem_ringHomDomainSubring_and_eq H H1 hu e q).2
      rw [hq] at this
      exact this)
    (fun w => IsLocallyConstant.desc _ Subtype.val
      ((lc w.1).comp_continuous continuous_subtype_val) Subtype.val_injective)
  exact ⟨g.1, fun w hw => hg ⟨w, hw⟩⟩

theorem lT_of_ringMapsConjugate (h : RingMapsConjugate) : lT := fun _ _ _ => h

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
