import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.AsaiLift

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Main.Top

theorem GoodFieldAsaiLifts.pack (tn : Ten) (R : Family)
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (fu : FunctorialOnAdmissible K R) (c : Gal(E/K)) (d : Module.finrank K E = 2) (hc : c ≠ 1)
    {f : RealIsobaricSum E} {δ : Sys E} {s : ℂ} (h : Has f δ) (o : IsGoodFieldOrRankOne δ) (hs : s = 1 ∨ s = -1) : ∃ (m : ℕ) (r : Twisted.AsaiLift.W Gal(E/K) f.rank →* UnitaryMatrixGroup₂ m) (Y : RealIsobaricSum K) (γ : Sys K),
      IsContinuousOnDual r ∧ Twisted.AsaiLift.Two c s r ∧ (Twisted.AsaiLift.dat K h).SatLift r Y ∧ IsAsai R c s f δ Y γ := by
  obtain ⟨_, cd, all⟩ := Twisted.AsaiLift.two d hc
  obtain ⟨r, co, t⟩ := Twisted.AsaiLift.exists_two tn hc all f.rank hs
  obtain ⟨cl, li⟩ := fu E (Twisted.AsaiLift.dat K h) fun _ => o
  obtain ⟨Y, γ, hY, rk, sl, fa, i, e⟩ := li _ r co
  exact ⟨_, r, Y, γ, co, t, sl, hY, by rw [rk, cd], fun w a ha => ⟨fun _ _ ne u ha' => Twisted.AsaiLift.split h hc all t cl (Descent.unr E) sl ha ne u ha',
    Twisted.AsaiLift.inert h hc all t cl (Descent.unr E) hs sl ha, Twisted.AsaiLift.ram h hc all t cl (Descent.unr E) hs fa ha⟩, Twisted.AsaiLift.inf h t i, Twisted.AsaiLift.loc h hc all t e⟩

end GeneralLinearForms.GoodFieldModel
