import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)

theorem s_rules : St_rules := by
  intro C L _ _ Θ hE
  obtain ⟨X, e⟩ := C.frame L Θ hE
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  refine ⟨fun K _ _ => ⟨?_, by simpa [reps] using (Descent.s_pre L Θ hE).sum K 0 Fin.elim0 nofun, fun _ _ a b => LanglandsGroupTheory.Represents.add a b⟩, ?_, fun K _ _ g α => ?_,
    fun K _ _ => ⟨_, Local.s_sub (Local.slicesOverRationalsImplication_holds Local.s_one) L Z Θ N hE hA K (FiniteCoverTheory.Main.setting.labels hE hA hι K).1.some⟩⟩
  · have := GoodFieldModel.Name.ring X.toFrame2 K
    rwa [e] at this
  · rintro K _ _ S a _ l ⟨f, rfl, hf⟩
    obtain ⟨E, h⟩ := (s_eig K).1 f S a hf
    exact (FormsAsCovers.Close.represents_low hE Θ l (Link.toReleaseK E)).congr (S.eventually_cofinite_notMem.mono h)
  · have h := ((endAll X K).1 g.1 g.2).1 α
    rwa [e] at h

end GeneralLinearForms.Soluble
