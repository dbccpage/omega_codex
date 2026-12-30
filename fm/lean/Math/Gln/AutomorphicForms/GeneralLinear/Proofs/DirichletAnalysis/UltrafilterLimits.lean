import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Set
open scoped NNReal ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FreeUltrafilterLimits

theorem tend (u : ℕ → ℝ≥0∞) : Tendsto u (hyperfilter ℕ) (𝓝 (GeneralLinearForms.DirichletAnalysis.ul u)) := by
  have h := Ultrafilter.le_nhds_lim ((hyperfilter ℕ).map u)
  exact h

theorem uniq (u : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (h : Tendsto u (hyperfilter ℕ) (𝓝 c)) : GeneralLinearForms.DirichletAnalysis.ul u = c :=
  tendsto_nhds_unique (tend u) h

theorem main : GeneralLinearForms.DirichletAnalysis.UltrafilterLimitRules := by
  refine ⟨tend, uniq, ?_, ?_⟩
  · intro a u u'
    apply uniq
    have h1 : Tendsto (fun n => (a : ℝ≥0∞) * u n) (hyperfilter ℕ) (𝓝 ((a : ℝ≥0∞) * GeneralLinearForms.DirichletAnalysis.ul u)) :=
      ENNReal.Tendsto.const_mul (tend u) (Or.inr ENNReal.coe_ne_top)
    exact h1.add (tend u')
  · intro u hu
    exact (tend u).eventually (gt_mem_nhds hu)

end GeneralLinearForms.Proofs₂.FreeUltrafilterLimits
