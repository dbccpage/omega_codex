import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.HaarFubini
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.AntifixedSubgroup
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitMeasureSplitting
open NumberField IsDedekindDomain MeasureTheory ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
open scoped Classical

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (w : RamanujanSelberg.Pl k)

def conjCompletionMap (y : w.adicCompletion k) : (conjOf w).adicCompletion k := (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y)).2 (conjOf w)

theorem completionConj_add (a b : (conjOf w).adicCompletion k) :
    ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw g w (a + b) = ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw g w a + ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw g w b := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw; rw [singleAdele_add₂, map_add]; rfl

theorem conjCompletionMap_add (a b : w.adicCompletion k) : conjCompletionMap g w (a + b) = conjCompletionMap g w a + conjCompletionMap g w b := by
  unfold conjCompletionMap; rw [singleAdele_add₂, map_add]; rfl

theorem cw_conjCompletionMap (y : w.adicCompletion k) : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw g w (conjCompletionMap g w y) = y := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw conjCompletionMap
  rw [← conj_single_eq_single_conjOf g.c g.hc w y, ArtinGaloisProofs.a12_conj.c_invol g.c g.hc, singleAdele_snd_apply_self₂]

theorem cont_ev (u : RamanujanSelberg.Pl k) : Continuous (fun x : RamanujanSelberg.Ad k => x.2 u) :=
  (RestrictedProduct.continuous_eval u).comp continuous_snd

theorem continuous_completionConj₂ : Continuous (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw g w) :=
  (cont_ev w).comp (g.hc.1.comp (continuous_singleAdele₂ (conjOf w)))

theorem continuous_conjCompletionMap : Continuous (conjCompletionMap g w) :=
  (cont_ev (conjOf w)).comp (g.hc.1.comp (continuous_singleAdele₂ w))

def mS (a : w.adicCompletion k) : AntiInvariantAdeles g.c :=
  ⟨ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a - g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a), by
    rw [mem_Am, map_sub, ArtinGaloisProofs.a12_conj.c_invol g.c g.hc, neg_sub]⟩

theorem mS_map_add (a b : w.adicCompletion k) : mS g w (a + b) = mS g w a + mS g w b := by
  apply Subtype.ext
  show ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (a + b) - g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (a + b)) =
    (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a - g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a)) + (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w b - g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w b))
  rw [singleAdele_add₂, map_add]; abel

theorem continuous_splitLocalSection₂ : Continuous (mS g w) :=
  ((continuous_singleAdele₂ w).sub (g.hc.1.comp (continuous_singleAdele₂ w))).subtype_mk _

variable (N r : ℕ)

abbrev SplitLocalCoordinates : Type := ((ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → w.adicCompletion k) × (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → w.adicCompletion k)) ×
  (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → w.adicCompletion k)

def SplitCoordinateProjection : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.KernelCoordinateDomain g N r →+ SplitLocalCoordinates w N r :=
  AddMonoidHom.mk' (fun b => ((fun p => (b.1 p).1.2 w, fun p => (b.2 p).2 w),
      fun p => ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw g w ((b.2 p).2 (conjOf w)))) (fun a b => by
    refine Prod.ext (Prod.ext (funext fun p => rfl) (funext fun p => rfl)) (funext fun p => ?_)
    exact completionConj_add g w _ _)

def SplitCoordinateSection : SplitLocalCoordinates w N r →+ ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.KernelCoordinateDomain g N r :=
  AddMonoidHom.mk' (fun z => (fun p => mS g w (z.1.1 p),
      fun p => ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (z.1.2 p) + ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (conjCompletionMap g w (z.2 p)))) (fun a b => by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · exact mS_map_add g w _ _
    · show ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (a.1.2 p + b.1.2 p) + ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (conjCompletionMap g w (a.2 p + b.2 p)) =
        (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (a.1.2 p) + ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (conjCompletionMap g w (a.2 p))) +
        (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (b.1.2 p) + ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (conjCompletionMap g w (b.2 p)))
      rw [conjCompletionMap_add, singleAdele_add₂, singleAdele_add₂]; abel)

theorem continuous_splitLocalProjection : Continuous (SplitCoordinateProjection g w N r) := by
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
  · exact continuous_pi fun p => (cont_ev w).comp (continuous_subtype_val.comp ((continuous_apply p).comp continuous_fst))
  · exact continuous_pi fun p => (cont_ev w).comp ((continuous_apply p).comp continuous_snd)
  · exact continuous_pi fun p => (continuous_completionConj₂ g w).comp ((cont_ev (conjOf w)).comp ((continuous_apply p).comp continuous_snd))

theorem continuous_splitLocalSection : Continuous (SplitCoordinateSection g w N r) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun p => (continuous_splitLocalSection₂ g w).comp ((continuous_apply p).comp (continuous_fst.comp continuous_fst))
  · exact continuous_pi fun p => ((continuous_singleAdele₂ w).comp ((continuous_apply p).comp (continuous_snd.comp continuous_fst))).add
      ((continuous_singleAdele₂ (conjOf w)).comp ((continuous_conjCompletionMap g w).comp ((continuous_apply p).comp continuous_snd)))

theorem PH_SH_eq_self (hw : w ≠ conjOf w) (z : SplitLocalCoordinates w N r) : SplitCoordinateProjection g w N r (SplitCoordinateSection g w N r z) = z := by
  have hw' : conjOf w ≠ w := fun e => hw e.symm
  refine Prod.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) (funext fun p => ?_)
  · show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (z.1.1 p)).2 w - (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (z.1.1 p))).2 w = z.1.1 p
    rw [singleAdele_snd_apply_self₂, c_supp g.c g.hc w _ w hw, sub_zero]
  · show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (z.1.2 p)).2 w + (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (conjCompletionMap g w (z.2 p))).2 w = z.1.2 p
    rw [singleAdele_snd_apply_self₂, singleAdele_snd_eq_zero_of_ne _ _ hw, add_zero]
  · show ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.cw g w ((ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (z.1.2 p)).2 (conjOf w) +
      (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (conjCompletionMap g w (z.2 p))).2 (conjOf w)) = z.2 p
    rw [singleAdele_snd_apply_self₂, singleAdele_snd_eq_zero_of_ne _ _ hw', zero_add, cw_conjCompletionMap]

end ArtinGaloisProofs.SplitOrbitMeasureSplitting
