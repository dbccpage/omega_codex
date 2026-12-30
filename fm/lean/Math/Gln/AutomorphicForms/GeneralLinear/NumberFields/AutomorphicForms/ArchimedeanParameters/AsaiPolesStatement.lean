import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Statement

open NumberField Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

def AsaiPoles : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (c : Gal(E/K)),
  Module.finrank K E = 2 → c ≠ 1 → ∀ (R : Family) (f : RealIsobaricSum E) S δ Y γ Y' γ' l l' T T', Has f δ → IsUnimodularCuspidalOff S δ →
  IsAsai R c 1 f δ Y γ → IsAsai R c (-1) f δ Y' γ' → Link.Whole γ l T → Link.Whole γ' l' T' →
    (T + T' = 0 ∨ ∃ u : ℝ, T + T' = {u} ∧ ∀ᶠ w in cofinite, δ (below (c : E →+* E) w) = (cj δ w).map (· * qs w (-(u * I)))) ∧
    ((∀ᶠ w in cofinite, δ (below (c : E →+* E) w) = cj δ w) → T + T' = {0})

def JoinPoles : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → AllWeakTransfers → AsaiPoles

end GeneralLinearForms.Twisted
