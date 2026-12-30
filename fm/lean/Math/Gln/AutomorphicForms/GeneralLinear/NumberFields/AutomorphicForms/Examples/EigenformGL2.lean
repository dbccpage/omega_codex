import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SatakeParametersRankTwo
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms

open NumberField RamanujanSelberg Matrix Matrix.GeneralLinearGroup MeasureTheory
open RankTwoForms.Statement (diagonalGL)
open Automorphic (localGL)

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top GeneralLinearForms.LanglandsGroupStatements

namespace EigenformCuspidality
variable {K : Type} [Field K] [NumberField K]

theorem jFin_eq (v : Pl K) (h : GL (Fin 2) (v.adicCompletion K)) : finitePlaceEmbedding v h = localGL v h := by
  refine RamanujanBound.Cusp.GA.ext ((RamanujanBound.Cusp.compArch_matrixAt h).trans (Automorphic.arch_localGL h).symm) fun w => ?_
  by_cases e : w = v
  · subst e; exact (RamanujanBound.Cusp.comp_matrixAt h).trans (Automorphic.ev_localGL h).symm
  · exact (RamanujanBound.Cusp.comp_matrixAt_ne e h).trans (Automorphic.ev_localGL_ne e h).symm

theorem cuspidal (E : RankTwoForms.Statement.Eigenform K) : IsCuspidalK E.φ := by
  intro _ _ μ _ i h0 h2 g
  obtain rfl : i = 1 := by omega
  have := s_Ra_adelesLocallyCompact K
  have : CompactSpace (AdeleClassK K) := compact_cls
  let p : (Fin 2 → Fin 2 → AdeleClassK K) →+ AdeleClassK K := ⟨⟨fun x => x 0 1, rfl⟩, fun _ _ => rfl⟩
  have cp : Continuous p := by show Continuous fun x : Fin 2 → Fin 2 → AdeleClassK K => x 0 1; fun_prop
  have := Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ p cp fun y => ⟨fun _ _ => y, rfl⟩
  have cu : Continuous fun x : Ad K => upperRightHom x := by
    refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
    · fin_cases a <;> fin_cases b <;> simp <;> fun_prop
    · show Continuous fun x : Ad K => !![1, -x; 0, 1] a b
      fin_cases a <;> fin_cases b <;> simp <;> fun_prop
  have c : Continuous fun x : AdeleClassK K => E.φ (upperRightHom x.out * g) := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 ((E.continuous.comp (cu.mul_const g)).congr fun x => ?_)
    obtain ⟨⟨_, a, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 K) K) x
    have m : GeneralLinearGroup.map (algebraMap K (Ad K)) (upperRightHom a) = upperRightHom (algebraMap K (Ad K) a) := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      fin_cases a <;> fin_cases b <;> simp
    show E.φ (upperRightHom x * g) = E.φ (upperRightHom (x : AdeleClassK K).out * g)
    rw [h, add_comm, AddChar.map_add_eq_mul, mul_assoc, ← E.left (upperRightHom a), m]
  have z := E.cuspidal (μ.map p) g
  rw [integral_map cp.measurable.aemeasurable c.aestronglyMeasurable] at z
  simp only [RankTwoSatakeParameters.uni_eq]
  exact z
end EigenformCuspidality

theorem s_one (K : Type) [Field K] [NumberField K] : St_one K := by
  intro E
  have := s_Ra_adelesLocallyCompact K
  refine ⟨(adelicAnalysis_cusp_holds K 2 E.φ).2 E.continuous (cuK ⟨E.ne_zero, E.continuous, E.bounded, E.left, EigenformCuspidality.cuspidal E⟩)
    (fun z => ⟨_, fun g => by rw [RankTwoSatakeParameters.dia_two_eq_diagonalGL, E.central]⟩) E.bounded E.ne_zero, fun v hv => (s_cos K v E.φ _ _).2 ⟨fun k hk g => ?_, fun ϖ hϖ g => ⟨?_, ?_⟩⟩⟩
  · rw [EigenformCuspidality.jFin_eq]
    refine E.invariant g (Automorphic.localGL_mem ?_)
    rw [Automorphic.localLevel_eq_top (Automorphic.absAt_eq_one hv), RamanujanBound.Cusp.Spectrum.localLevel_top]
    exact hk
  · rw [RankTwoSatakeParameters.heckeOperatorU_eq_finsum, opV]
    simp only [EigenformCuspidality.jFin_eq, map_mul, Automorphic.localGL_upper, Automorphic.localGL_diagonal, map_one, ← mul_assoc]
    exact E.hecke v ϖ hv hϖ g
  · have c (z : (Ad K)ˣ) : g * diagonalGL z z = diagonalGL z z * g := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      fin_cases a <;> fin_cases b <;> simp [diagonalGL, mul_apply, mul_comm]
    rw [RankTwoSatakeParameters.dia_two_eq_diagonalGL, EigenformCuspidality.jFin_eq, Automorphic.localGL_diagonal, E.det v ϖ hv hϖ]
    exact (congrArg _ (c _)).trans (E.central _ g)

end GeneralLinearForms.Examples₂
