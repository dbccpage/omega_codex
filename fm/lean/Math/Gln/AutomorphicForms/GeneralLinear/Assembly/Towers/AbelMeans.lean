import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.AbelMeansAnalytic
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Filter RamanujanSelberg Topology
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans

theorem s_abel : St_abel := by
  intro mn dg K _ _ φ ⟨C, hC⟩ hW
  have q1 : ∀ v : Pl K, 1 < q v := fun v => one_lt_two.trans_le ((Main.Top.numberFieldPlaces_residueCard_holds K).1 v)
  have q0 : ∀ v : Pl K, 0 < q v := fun v => one_pos.trans (q1 v)
  have lp : ∀ v : Pl K, 0 < Real.log (q v) := fun v => Real.log_pos (q1 v)
  have sm := (Main.Top.s_TraceMeans_St_mean K ∅).1
  have : Countable (Pl K) := Set.countable_univ_iff.1 ((sm 2 one_lt_two).countable_support.mono fun v _ =>
    (mul_pos (lp v) (Real.rpow_pos_of_pos (q0 v) _)).ne')
  have e : ∀ (v : Pl K) (ε b : ℝ), Real.log (q v) / q v * b * Real.exp (-ε * Real.log (q v)) = b * (Real.log (q v) * q v ^ (-(ε + 1))) := fun v ε b => by
    rw [neg_add', Real.rpow_sub_one (q0 v).ne', Real.rpow_def_of_pos (q0 v), mul_comm (-ε)]; ring
  have h := abel_sum (fun v : DegOne K => Real.log (q v.1) / q v.1 * φ v.1) (fun v => Real.log (q v.1)) (fun v => (lp _).le) (fun ε hε => by
    refine .of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (((sm (ε + 1) (by linarith)).mul_left C).subtype _)
    rw [abs_mul, abs_of_pos (div_pos (lp _) (q0 _)), e]
    exact mul_le_mul_of_nonneg_right (by simpa using hC v.1) (mul_pos (lp _) (Real.rpow_pos_of_pos (q0 _) _)).le) hW
  have t : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (sub_self _)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun σ (h : 1 < σ) => Set.mem_Ioi.2 (sub_pos.2 h)⟩
  let D : Set (Pl K) := {v | (Ideal.absNorm v.asIdeal).Prime}
  have bd : ∀ T : Set (Pl K), Bd (T.indicator fun v => (φ v : ℂ)) := fun T => ⟨C, fun v => (norm_indicator_le_norm_self _ _).trans (hC v)⟩
  have h1 : HasDirichletMean₂ (D.indicator fun v => (φ v : ℂ)) 0 := by
    refine ((Complex.continuous_ofReal.tendsto' 0 0 rfl).comp (h.comp t)).congr fun σ => ?_
    simp only [Function.comp, e, sub_add_cancel, mean, Finset.notMem_empty, if_false]
    rw [Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    refine (tsum_subtype D fun v => ((φ v * (Real.log (q v) * q v ^ (-σ)) : ℝ) : ℂ)).trans (tsum_congr fun v => ?_)
    by_cases hv : v ∈ D <;> simp [hv]
  have h2 := (dg K).small _ (bd Dᶜ) (.of_forall fun v hv => Set.indicator_of_notMem (not_not.2 (((dg K).deg v).2.2 hv)) _)
  simpa only [Set.indicator_self_add_compl, add_zero] using (mn K).add _ _ _ _ (bd D) (bd Dᶜ) h1 h2

end GeneralLinearForms.LanglandsGroupStatements
