import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.PreimageField

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem equivIntermediateFieldImage_algebraMap (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (y : L) :
    equivIntermediateFieldImage f hfs F (algebraMap L F y) = algebraMap L _ (inducedBaseAut f hf hfs y) := by
  apply Subtype.ext
  rw [equivIntermediateFieldImage_coe]
  show f (algebraMap L A y) = algebraMap L A (inducedBaseAut f hf hfs y)
  rw [inducedBaseAut_spec]

theorem equivIntermediateFieldImage_symm_algebraMap (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (y : L) :
    (equivIntermediateFieldImage f hfs F).symm (algebraMap L _ y) = algebraMap L F ((inducedBaseAut f hf hfs).symm y) := by
  apply Subtype.ext
  rw [equivIntermediateFieldImage_symm_coe]
  show f.symm (algebraMap L A y) = algebraMap L A ((inducedBaseAut f hf hfs).symm y)
  rw [inducedBaseAut_symm_spec]

theorem finrank_intermediateFieldPreimage (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) :
    Module.finrank L F = Module.finrank L (intermediateFieldPreimage₂ f.symm hfs F) := by
  refine Algebra.finrank_eq_of_equiv_equiv (inducedBaseAut f hf hfs) (equivIntermediateFieldImage f hfs F) ?_
  ext y
  exact congrArg Subtype.val (equivIntermediateFieldImage_algebraMap f hf hfs F y).symm

noncomputable def conjAutFromImage (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (g : intermediateFieldPreimage₂ f.symm hfs F ≃ₐ[L] intermediateFieldPreimage₂ f.symm hfs F) :
    F ≃ₐ[L] F :=
  AlgEquiv.ofRingEquiv (f := ((equivIntermediateFieldImage f hfs F).trans g.toRingEquiv).trans (equivIntermediateFieldImage f hfs F).symm)
    (fun y => by
      simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
      rw [equivIntermediateFieldImage_algebraMap f hf hfs, AlgEquiv.commutes, equivIntermediateFieldImage_symm_algebraMap f hf hfs,
        RingEquiv.symm_apply_apply])

noncomputable def conjAutToImage (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (g : F ≃ₐ[L] F) :
    intermediateFieldPreimage₂ f.symm hfs F ≃ₐ[L] intermediateFieldPreimage₂ f.symm hfs F :=
  AlgEquiv.ofRingEquiv (f := ((equivIntermediateFieldImage f hfs F).symm.trans g.toRingEquiv).trans (equivIntermediateFieldImage f hfs F))
    (fun y => by
      simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
      rw [equivIntermediateFieldImage_symm_algebraMap f hf hfs, AlgEquiv.commutes, equivIntermediateFieldImage_algebraMap f hf hfs,
        RingEquiv.apply_symm_apply])

end G
end PadicSections
