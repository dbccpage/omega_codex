import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
noncomputable section
theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.barLoc_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.BarLoc := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.BarLoc
  intro hCS k _ _ g N w y y' h
  have hc := (hCS k g.c g.hc).2
  refine Units.ext (Matrix.ext fun a b => ?_)
  show (g.c (y.val a b)).2 w = (g.c (y'.val a b)).2 w
  have hab : (y.val a b).2 (conjOf w) = (y'.val a b).2 (conjOf w) := congrArg (fun M => M.val a b) h
  have hS : ∀ (p q : RamanujanSelberg.Ad k) (v : RamanujanSelberg.Pl k), (p - q).2 v = p.2 v - q.2 v := fun p q v => rfl
  have e := hc (y.val a b - y'.val a b) w
  rw [map_sub, hS, hS, hab, sub_self, norm_zero] at e
  exact sub_eq_zero.1 (norm_eq_zero.1 e)
