import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def ConjStd : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [NumberField.IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  (∀ x, c (c x) = x) ∧ ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(c x).2 w‖ = ‖x.2 (ArtinGalois.PW.conjOf w)‖
def StandardConjugationClaim : Prop := ConjStd
end ArtinGalois.BaseChangeLemmaOfInputs
