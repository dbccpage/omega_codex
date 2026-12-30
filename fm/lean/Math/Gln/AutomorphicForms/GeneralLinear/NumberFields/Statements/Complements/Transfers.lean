import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.TransfersStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.MainStatements₂
theorem Fields2.aut {K : Type} [Field K] [NumberField K] {a : SatakeSystemBackground.Sys K} (w : LanglandsGroupStatements.IsWeaklyAutomorphic a) : Fields2.Automorphic a :=
  ((Local.s_lr K (Descent.unr K)).full a w).imp fun _ h => h.1

theorem Fields2.free [Footing] : Fields2.Free := ⟨KunzeStein.formItself, Cyclic.main, fun K _ _ r h => ((Footing.two K).artin r h).imp fun _ a => ⟨aut a.1, a.2⟩,
  fun K _ _ f S a n p => aut ((Footing.two K).up S a ⟨f, n, p⟩), fun K _ _ f S a n p => aut ((Footing.two K).down S a ⟨f, n, p⟩)⟩

theorem transfers_iff : AdelicTransferComparison.Transfers ↔ ∀ (K : Type) [Field K] [NumberField K], Good K := by
  refine ⟨allGood, fun g => (AdelicTransferComparison.equiv AdelicTransferComparison.cusps).2 fun k _ _ => ?_⟩
  obtain ⟨⟨-, -, -, -, h⟩, R, A, -, h'⟩ := Fields.final
  refine ⟨fun f f' => ((h k (g k)).1.ramanujan.1.2.2.1 f f').imp fun _ a => a.2.2.1, fun K _ _ _ => ?_⟩
  obtain ⟨-, c1, c6⟩ := (h' k (g k)).2.transfers K (g K)
  refine ⟨fun f => (c1 f).imp fun Y a => ?_, fun f => (c6 f).imp fun _ a => a.2.2.1⟩
  filter_upwards [Extension.up (K := k) (E := K) (p := fun _ => True) (.of_forall fun _ => trivial)] with v u b s
  exact a.2.2.1 v b fun w e => ⟨(u w e).1, s w e⟩
end GeneralLinearForms.MainStatements₂
