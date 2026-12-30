import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.WeilCharactersFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Compatibility
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

theorem endClassOf [Footing] : EndClass := by
  refine ⟨fun p H o f => ?_, fun K _ _ => have := Main.Top.s_Ra_adelesLocallyCompact K; ⟨s_onto K, s_compatible K⟩⟩
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  obtain ⟨a, b⟩ := (s_fields ℚ p (Rat.castHom _)).2.2 H fun w _ => LocalArtinMap₄.mem_weil.2 (DFunLike.congr_fun (Subsingleton.elim (move w (Rat.castHom _)) _))
  obtain ⟨N, _, _, _, _, e, he, le⟩ := a o f
  obtain ⟨E, hE, -⟩ := b N e he le
  exact ⟨E, _, inferInstance, _, hE⟩

theorem endClass : EndClass := @endClassOf Footing.free

end GeneralLinearForms.Deligne
