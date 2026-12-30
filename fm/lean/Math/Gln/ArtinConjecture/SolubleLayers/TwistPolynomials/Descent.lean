import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Main
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Ramification
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Passes.resid_alt (h : C.Passes L χ w) (ha : C.Anti L χ) (f : FreeInert D L L' w w' π) (r : C.Reg L' χ) :
    ∃ M : Pair ι' C.κ, SkewPair id (rk D L') M ∧ ∀ e, Invariant L L' w' (M e) ∧ pminor (M e) = C.P L' C.red χ w' e :=
  Descent.resid_alt h ha f r

theorem Passes.descent (h : C.Passes L χ w) (ha : C.Anti L χ) (f : FreeInert D L L' w w' π) (r : C.Reg L' χ) (st : ∀ a, C.Steep L L' (w' a)) :
    ∃ M : Pair ι' C.Ω, (∀ e, IsSkew id (M e) ∧ Invariant L L' w' (M e) ∧ pminor (M e) = C.P L' C.inc χ w' e) ∧
      ((∀ H : Pair ι' C.κ, (∀ e, IsSkew id (H e) ∧ Invariant L L' w' (H e) ∧ pminor (H e) = C.P L' C.red χ w' e) → rk D L' ≤ (diff H).rank) →
        (diff M).rank ≤ rk D L') := Descent.descent h ha f r st
end Ctx
end ArtinSoluble.G
