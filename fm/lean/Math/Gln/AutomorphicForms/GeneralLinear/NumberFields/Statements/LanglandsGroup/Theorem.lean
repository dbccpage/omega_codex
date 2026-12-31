import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.ComplexLGroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.ModelExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

namespace GeneralLinearForms.MainStatements₂.Group
open _root_.GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := world.elim fun W =>
  ⟨fun _ _ _ _ _ => classes W g, fun _ _ _ _ _ => lift W g, fun _ _ _ _ _ => poles g W, fun _ _ _ _ _ _ _ _ => transfer g (frobenius W),
    fun _ _ _ _ _ => incomplete W g, fun F _ _ _ => induction W g F⟩

theorem shape (W : CommonWitness) : Shape W.L := ⟨finiteImage W, frobenius W, fun _ _ _ ε => characters W ε (factor W ε)⟩

theorem group [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : Group Good W.L K where
  conjugate := CorrespondenceLemmas.conjugate W K
  finite := CorrespondenceLemmas.finite W K g
  infinite := CorrespondenceLemmas.infinite W K g
  eigenvalues := CorrespondenceLemmas.eigenvalues W K g
  weights := CorrespondenceLemmas.weights W K g
  line := CorrespondenceLemmas.line W
  satoTate _ := CorrespondenceLemmas.satoTate g
  joint _ _ _ _ _ ε _ π := ⟨joint_ex W ε π g, fun _ h => ⟨fun _ => joint_lift g (frobenius W) h, joint_law g h⟩⟩
  lift _ _ _ _ _ := character_lift_eq_trace W g
  absolute := CorrespondenceLemmas.absolute g W
  tensorInduction F _ _ _ := CorrespondenceLemmas.tensorInduction W g F
  asai F _ _ _ := CorrespondenceLemmas.asai W g F
  induction F _ _ _ ε P h := inductionL W g F ε P (.inr h)

theorem groupOnTransfers [Footing] (t : AdelicTransferComparison.Transfers) (W : CommonWitness) (K : Type) [Field K] [NumberField K] : GroupOnTransfers W.L K := ⟨finiteAll t W K, others t W⟩

end GeneralLinearForms.MainStatements₂.Group
