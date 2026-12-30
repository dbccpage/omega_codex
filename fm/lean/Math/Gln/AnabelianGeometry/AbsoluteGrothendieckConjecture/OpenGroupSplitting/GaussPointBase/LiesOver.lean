import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.Construction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def imageFieldGaussBaseOver (P : gaussFieldModel p d) (hHT : openActionHodgeTateData p d e act c up) (Q : finiteExtOpenFixer act m) (t N : ℕ)
    (hm : 0 < m) : openImageBaseOver d e act c up (imageFieldGaussBase P hHT Q t N hm) where
  io := P.PadicComplexEmbeddingPart.io
  io_norm := P.PadicComplexEmbeddingPart.io_norm
  memIffMemRangeEmbedding := fun _ => RingHom.mem_fieldRange
  res := P.PadicComplexEmbeddingPart.res.comp (imageFieldFixer P Q.K).subtype
  res_cont := P.PadicComplexEmbeddingPart.res_cont.comp continuous_subtype_val
  res_open := isOpen_range_res_imageFieldFixer P Q.K Q.fix_open
  io_equiv := fun σ x => P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant σ.1 x
  chi_eq := fun _ => rfl
  ι_eq := fun _ => rfl
  hd := rfl
  he := rfl
  hh := rfl
  act_eq := fun σ a =>
    congrArg (fun f : padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e) => f a) (hom_restrictToActingGroup P Q σ)
  c_eq := fun _ _ => rfl
  up_eq := fun _ _ => rfl
  smul_parameter_eq := fun σ j => gaussPointHomogeneousCoords_fix P σ.1 j
  De_of := fun σ hσ => fix_gaussPointClosedField_of_fix_padicComplex P σ.1 hσ
  res_mem := fun σ => Q.fix_le σ.2

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
