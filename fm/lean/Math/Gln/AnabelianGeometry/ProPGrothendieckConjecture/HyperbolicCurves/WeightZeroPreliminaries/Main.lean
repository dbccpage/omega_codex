import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.TateVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem f1_holds : ProPGrothendieck.HyperbolicCurves.F1 := by
  intro p _ X hp t B J l rc ⟨S, fS, hS⟩ V hV
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V hV.1).2.2.2 (insert t S) (fS.insert t)
  refine eq_zero_of_smul_eq_cyclotomicChar_mul_via_tate hp U _ fun σ m => ?_
  obtain ⟨s, s1, s2, rfl⟩ := hU σ m
  obtain ⟨s0, s1⟩ := mem_Fx_insert_iff.1 s1
  have k := (fieldNaturality_holds p X hp t B J 2 _ rc V hV).2.1 s
  rw [s0, s2, th_congr_germ (σ := fun s => !![1, l s; 0, 1]) (gm_mono_germ (hS _ (inv_mem s1)) fun g hg => by
    rw [inv_inv, map_inv] at hg
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j
    · exact smul_one (X.res s : padicAbsGaloisGroup p)
    · exact smul_inv_smul (X.res s : padicAbsGaloisGroup p) _
    · exact smul_zero (X.res s : padicAbsGaloisGroup p)
    · exact smul_one (X.res s : padicAbsGaloisGroup p))] at k
  exact (congrFun (congrFun k 0) 1).symm
end ProPGrothendieck.HyperbolicCurves
