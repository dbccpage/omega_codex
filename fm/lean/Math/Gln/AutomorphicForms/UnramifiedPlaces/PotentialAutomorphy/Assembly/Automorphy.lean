import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.InductionOnRank
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Transfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps

open RamanujanSelberg
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem automorphy_of (l : Leaves) (lat : Lattice) (rig : Rigid) (cv : Conv) (one : B.One) (pre : Descent.St_pre) (H : ∀ n, RamanujanBound.Statement.Ramanujan n)
    (t : AdelicTransferComparison.Transfers) : NoTransfers.AutomorphyOverRat := by
  intro L _ _ Θ hE γ hγ
  have U := unr_of H
  have pr := prods_of t
  have ex := exFin_of H t
  have P := pre L Θ hE
  have la := l.law L Θ hE
  have A : AllAlg fun _ _ _ => LanglandsGroupTheory.Represents Θ := fun K _ _ => l.alg K _ (P.congr K) (la K)
  have ch := l.chars U L Θ hE
  have es := l.es U _ P A (l.both l.empty l.law l.alg H t L Θ hE) (l.count L Θ hE)
  have dim := l.dim l.fam l.compactGroupFewEigenvalues₂ l.simple U pr (l.good lat l.width l.moment l.limit l.generic) _ la A
  have K : ParameterClassHypotheses fun _ _ _ => LanglandsGroupTheory.Represents Θ := ⟨U, pr, ex, P, A, ch, es, dim, l.down _ P A, l.dir⟩
  have seed : ∀ n ≥ 2, Seed (fun _ _ _ => LanglandsGroupTheory.Represents Θ) n := fun n hn => by
    rcases Nat.eq_or_lt_of_le hn with rfl | h3
    · exact l.two (l.fields U ex) _ K
    · exact l.high _ K n h3
  exact automorphic (U ℚ) P A ch (l.twists U one L Θ hE ch A) l.corr rig l.places seed cv γ hγ

theorem potential_of_automorphy (p : WeaklyAutomorphicIsPotential) (a : NoTransfers.AutomorphyOverRat) : Descent.Potential := fun L _ _ Θ hE γ hγ => p γ (a L Θ hE γ hγ)

end UnramifiedPlaces.PotentialAutomorphy
