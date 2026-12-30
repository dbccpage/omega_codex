import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Composition

open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Fields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.MainTheorems₃ GeneralLinearForms.Descent
open GeneralLinearForms.Twisted (ArchFamily)
open GeneralLinearForms.GoodFieldModel (GoodField LocalAt)

def St_start : Prop := AllFields ∧ (Core → (Main.Laplace ∧ ZeroCharacter ∧ LeastEigenvalue) ∧ GoodField ℚ ∧ GoodField GaussianRationalField)
def St_add : Prop := Frame4 → ∀ (K : Type) [Field K] [NumberField K], GoodField K → WPr K ∧ InfinitesimalCharactersAdd K
def St_more : Prop := Core → GlobalAt ℚ → ∀ (K : Type) [Field K] [NumberField K], GoodField K → GlobalAt K → ParameterFreeClauses K
def St_added : Prop := ∀ (R : Family) (A : ArchFamily) (K : Type) [Field K] [NumberField K], GlobalAt K → ParameterFreeClauses K → LocalAt K R A → AddedAt K
def St_level : Prop := ∀ (R : Family) (A : ArchFamily), GlobalAt ℚ → ParameterFreeClauses ℚ → LocalAt ℚ R A → AddedAt ℚ → LeastEigenvalueAtLevel R A → MaassAtLevel ∧ QuarterAtLevel R A

theorem globalAt (ad : St_add) (C : Core) (K : Type) [Field K] [NumberField K] (g : GoodField K) : GlobalAt K := by
  obtain ⟨i, b⟩ := id g
  have rep (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (hE : LanglandsGroupTheory.Equipped L) (α : Sys K) :
      LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α := by
    obtain ⟨X, e⟩ := C.frame L Θ hE
    have h := ((endAll X K).1 i b).1 α
    rwa [e] at h
  have np : FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι := fun L _ _ Θ Z N ι hE hA hι Λ => by
    obtain ⟨M, rfl⟩ := I.exists_family hE hA hι Λ
    have e := (endInf (frame4 C hE hA M hι.choose_spec.1 hι.choose_spec.2) K).1 i b
    exact ⟨e.1, e.2.2.1⟩
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some
  let F := frame4 C hE hA Λ hι.choose_spec.1 hι.choose_spec.2
  have eQ := (rationalFieldConclusion_holds F.toFrame).2.1
  have m := ((endAll F.toFrame3 K).1 i b).1
  have w := ad F K g
  have o := (towerFieldConclusionImplication_holds eQ).2.2.2 K i b w.1 w.2
  have gr := G.grandOver F.toFrame o.1 o.2.2.1 (FunctorialLifts₂.lifts (auxiliary_assembly_step_holds K) (allFieldsUnramifiedCharacterRules_holds K) o.1 (FunctorialLifts₂.autK F.toFrame3 K (fun _ c h => (m c).2 h.wa) fun α => (m α).1))
  have e := (endInf F K).1 i b
  have x := exactLifts exactUnramifiedLifts_holds ⟨F.toFrame3, fun E _ _ => s_sub (slicesOverRationalsImplication_holds Local.s_one) L Z Θ N hE hA E (Λ E)⟩ K i b o.1
  have y := whole eQ K (Descent.unr K) i
  have cov := C.coverK i b
  exact {
    systems := s_lr K (Descent.unr K)
    ramanujan := ⟨o.1, o.2.1⟩
    riemann := ⟨gr.2.2, y.1, y.2.1, y.2.2.1 o.1.2.2.1⟩
    products := w
    transfers := o.2.2
    covers := ⟨cov, rep, np, AllFieldCorollaries.corollaries cov (AllFieldCorollaries.converse rep)⟩
    functoriality := ⟨x, e.2.1⟩
    grandRiemann := ⟨gr.2.1, y.2.2.2 x⟩
    satoTate := ⟨ST.allRanks K cov, (ST.steps K).2.2 cov fun _ _ _ _ _ _ _ h a j Λ => (np h a j Λ).1⟩
    artinType := ⟨e.2.2.2 (I.galois hE hA hι (Λ K)), artinAlmostEverywhereImplication_holds (s_name s_ex (numberFieldCharacterImplication_holds (rationalCharacterImplication_holds s_sh (s_cheb s_ex)))) F K i b⟩ }

theorem endGlobal_of (l1 : St_start) (l2 : St_add) (l4 : St_more) (C : Core) : EndGlobal :=
  have ⟨lap, gQ, gi⟩ := l1.2 C
  ⟨l1.1, lap, gQ, gi, fun K _ _ g => ⟨globalAt l2 C K g, l4 C (globalAt l2 C ℚ gQ) K g (globalAt l2 C K g)⟩⟩

theorem endGood_of (l5 : St_added) (l6 : St_level) (lo : GoodFieldModel.EndLocal) (C : Core) (e : EndGlobal) : EndGood := by
  obtain ⟨-, -, R, A, le, h⟩ := lo C
  obtain ⟨-, -, gQ, -, f⟩ := id e
  have a (K : Type) [Field K] [NumberField K] (g : GoodField K) := l5 R A K (f K g).1 (f K g).2 (h K g)
  exact ⟨e, R, A, ⟨le, l6 R A (f ℚ gQ).1 (f ℚ gQ).2 (h ℚ gQ) (a ℚ gQ) le⟩, fun K _ _ g => ⟨h K g, a K g⟩⟩

theorem endTowers_of (e : EndGood) (p : PrimeSteps) : EndTowers := ⟨e, fun K _ _ t => (s_tow p K t).1⟩

end GeneralLinearForms.Fields
