import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriLabelledTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : WhittakerRays.St_o0 → LocalCharactersFromHeckeCharacters → TwistIsCuspForm → HeckeCharacterAlmostUnramified → ExistsTwistedOrder := by
  intro ho0 hX0 htwF hchU k _ _ _ _ v ϖ t f ξ hL hE
  obtain ⟨θ, hθ, hcu⟩ := (hX0 k v ϖ t hL).2 ξ⁻¹
  obtain ⟨hc, hs⟩ := htwF k f.n f.φ θ hθ
  set f' : Form k := ⟨f.n, f.pos, _, hc f.cusp⟩ with hf'
  have hTw : Twf f θ f' := by
    filter_upwards [hE, (hchU k θ hθ).1] with u ⟨a, ha⟩ ⟨e, he, _⟩
    exact ⟨a, e, ha, he, hs u a e ha he⟩
  have hE' : Eigen f' := hTw.mono fun u ⟨a, e, _, _, ha⟩ => ⟨_, ha⟩
  obtain ⟨o, ho⟩ := ho0 k v f' hE'
  exact ⟨o, θ, f', hθ, fun x => by rw [hcu x]; rfl, hTw, ho⟩

end GeneralLinearForms.Proofs₂.IwahoriLabelledTwist
