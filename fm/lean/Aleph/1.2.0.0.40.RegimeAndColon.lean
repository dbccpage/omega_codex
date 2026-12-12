import Aleph.«0.0.2.3.3.DerivationBasic»

/-!
# Aleph.«1.2.0.0.40.RegimeAndColon»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/RegimeAndColon.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.40.RegimeAndColon` is a filing address.
-/


namespace SpineBridgeWitness
open Derivation
def selective : Regime := ⟨2,[1],[(0,[0])],[],[(0,1)]⟩
def blank : Regime := ⟨2,[1],[],[],[(0,1)]⟩
theorem selective_wf : selective.wf := by simp [Regime.wf, selective]
theorem blank_wf : blank.wf := by simp [Regime.wf, blank]
theorem selective_separates : separable selective 0 1 := by
  refine ⟨⟨0,[none]⟩, by decide, ?_⟩
  decide
theorem blank_collapses : collapsed blank 0 1 := by
  intro c _
  simp [derivable, blank]
inductive Token where | u | colon | a deriving DecidableEq
def withColon := [Token.u, Token.colon, Token.a]
def plain := [Token.u, Token.a]
def eraseColon (s : List Token) := s.filter (fun t => t != Token.colon)
theorem two_readings : eraseColon withColon = eraseColon plain ∧ withColon ≠ plain := by decide
theorem no_report_decoder : ¬ ∃ f : Unit → Bool, ∀ b : Bool, f () = b := by
  rintro ⟨f,h⟩
  have e := (h false).symm.trans (h true)
  exact Bool.noConfusion e
#print axioms selective_wf
#print axioms blank_wf
#print axioms selective_separates
#print axioms blank_collapses
#print axioms two_readings
#print axioms no_report_decoder
end SpineBridgeWitness
