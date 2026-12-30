import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.LogarithmicMean
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.RationalPlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent

namespace Means

theorem two_le (v : Pl ℚ) : 2 ≤ q v := (GeneralLinearForms.Main.Top.numberFieldPlaces_residueCard_holds ℚ).1 v

theorem summable_log_mul_rpow_rat_places : ∀ σ > (1 : ℝ), Summable fun v : Pl ℚ => Real.log (q v) * q v ^ (-σ) := fun σ hσ =>
  show Summable (dirichletMeanWeight (k := ℚ) σ) from (GeneralLinearForms.Main.Top.s_TraceMeans_St_mean ℚ ∅).1 σ hσ

theorem dirichletMean_of_logarithmicMean {φ : Pl ℚ → ℂ} {c : ℂ} (b : Means.Bd φ) (h : HasDirichletMean₂ φ c) : Tendsto (A (fun v : Pl ℚ => q v) φ) (𝓝[>] 1) (𝓝 c) :=
  abel two_le summable_log_mul_rpow_rat_places b (Tendsto.congr (fun σ => mean_eq_tsum_dirichletMeanWeight φ σ) h)

end Means

theorem s_dir : St_dir := by
  obtain ⟨M, L⟩ := Means.exists_bound_of_tendsto_nhdsGT_one Means.two_le Means.summable_log_mul_rpow_rat_places (Means.dirichletMean_of_logarithmicMean ⟨1, fun _ => norm_one.le⟩ (GeneralLinearForms.LanglandsGroupStatements.dirichletMeanRulesImplication_holds GeneralLinearForms.LanglandsGroupStatements.s_chr ℚ).one)
  exact ⟨M, ⟨fun φ c b h => L.lim φ c b (Means.dirichletMean_of_logarithmicMean b h), L.add, L.sum, L.star, L.ae, L.le⟩, L.corr⟩

theorem hasPositiveUpperDirichletMean_congr : PositiveUpperDirichletMeanCongr := fun _ _ b e h => Means.corr Means.two_le Means.summable_log_mul_rpow_rat_places b e h

theorem potentialAutomorphy_of_weaklyAutomorphic : WeaklyAutomorphicIsPotential := fun γ h => by
  obtain ⟨K, _, _, d, s, w⟩ := Places.pot (fun _ _ _ => IsWeaklyAutomorphic) γ h
  exact ⟨1, ∅, fun _ _ => ⟨K, _, _, d, fun _ _ x _ => s x, w⟩⟩

theorem s_places : St_places := Places.places _ _

end UnramifiedPlaces.PotentialAutomorphy
