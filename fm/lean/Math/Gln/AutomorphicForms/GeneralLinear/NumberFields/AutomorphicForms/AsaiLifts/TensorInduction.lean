import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.TensorInductionFormulas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Statement

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open AsaiTensorInduction

theorem AsaiTensorInduction.pack (wr : WreathRulesAndCycleRepresentatives) (ten : Ten) (cyc : St_cyc) (R : Family) (fu : Functorial R) (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    {f : RealIsobaricSum E} {δ : Sys E} (h : Has f δ) : ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois K N) (m : ℕ)
      (r : CompactLGroup Gal(N/K) (fun _ : Unit => E →ₐ[K] N) (fun _ => f.rank) →* UnitaryMatrixGroup₂ m) (Y : RealIsobaricSum K) (γ : Sys K),
      Ext K N E ∧ IsContinuousOnDual r ∧ TensorTraceFormula r ∧ (dat K N h).SatLift r Y ∧ IsTensor R f δ Y γ := by
  obtain ⟨N, i1, i2, i3, i4, cd, ex, cy⟩ := cyc K E
  obtain ⟨r, c, h1, hr⟩ := ten Gal(N/K) (E →ₐ[K] N) f.rank
  obtain ⟨cl, li⟩ := fu K N (dat K N h)
  obtain ⟨Y, γ, hY, rk, s, -, i, e⟩ := li _ r c
  exact ⟨N, i1, i2, i3, i4, _, r, Y, γ, ex, c, hr, s, hY, by rw [rk, ← cd, Nat.card_eq_fintype_card], sat h wr hr h1 cy cl s, inf h hr ex i, loc h hr ex e⟩

theorem tensorInductionOfFunctorial_holds : TensorInductionOfFunctorial := fun wr ten cyc R fu K E _ _ _ _ _ _ _ h =>
  have ⟨_, _, _, _, _, _, _, Y, γ, _, _, _, _, t⟩ := AsaiTensorInduction.pack wr ten cyc R fu K E h
  ⟨Y, γ, t⟩

end GeneralLinearForms.Twisted
