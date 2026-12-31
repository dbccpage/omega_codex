import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.Main
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.LocalComponent
namespace ArtinSoluble.X.A12.Loc.Bar
open NumberField ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGaloisProofs.a12_lift
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (Q : QL g.G)

theorem lift_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.Lift := ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.xLift_holds

theorem conj_inert (v h) : conjOf (g.Qi v h).w = (g.Qi v h).w := by rw [(g.hi v h).1]; exact not_not.1 h

theorem cpt_inert (std : ConjStd) (h : conjOf Q.w = Q.w) (y : RamanujanSelberg.G k N) : (cpt Q.w (g.bar y)).val = Q.entrywiseConjugate (cpt Q.w y).val := by
  have := std k g.c g.hc
  refine ArtinGaloisProofs.InertOutsideComparison.cpt_bar g Q this.1 this.2 (fun x z => ?_) h y
  obtain ⟨e, e1, e2⟩ : ∃ e : RamanujanSelberg.Ad k, e.1 = 1 ∧ ∀ w, e.2 w = 0 := ⟨(1, 0), rfl, fun _ => rfl⟩
  have f : ∀ w, (g.c e).2 w = 0 := fun w => norm_eq_zero.1 (by rw [this.2, e2, norm_zero])
  have m : x * g.c e = 0 := Prod.ext (mul_eq_zero_of_left z (g.c e).1) (mul_eq_zero_of_right x.2 (DFunLike.ext (g.c e).2 0 f))
  have m := congrArg g.c m
  rw [g.c.map_mul, this.1, g.c.map_zero] at m
  rw [← mul_one (g.c x).1, ← e1]; exact congrArg Prod.fst m

theorem jFin_inert (std : ConjStd) (h : conjOf Q.w = Q.w) {a b : GL (Fin N) (Q.w.adicCompletion k)} (e : Q.entrywiseConjugate a.val = b.val) :
    g.bar (RamanujanSelberg.finitePlaceEmbedding Q.w a) = RamanujanSelberg.finitePlaceEmbedding Q.w b := by
  have c := cpt_inert g Q std h (RamanujanSelberg.finitePlaceEmbedding Q.w a)
  rw [bar_jFin, jFin_cast h] at c ⊢
  rw [cpt_jFin_self, cpt_jFin_self] at c
  exact congrArg _ (Units.ext (c.trans e))

end ArtinSoluble.X.A12.Loc.Bar
