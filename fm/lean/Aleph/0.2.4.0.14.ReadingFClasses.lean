import Aleph.«1.2.0.0.23.FClassDistinctness»
import Aleph.«0.2.4.0.18.ResponsePrices»

/-!
# Aleph.«0.2.4.0.14.ReadingFClasses»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ReadingFClasses.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. FClassDistinctness is not a lake root. It also imports Aleph.«0.2.4.0.18.ResponsePrices», which imports pfp Derivation modules. Those Derivation names clash with Aleph.«0.0.2.3.3.DerivationBasic». The declarations in this file stay.
-/

/-! The archived five Reading-F representatives use unary or binary forms.
Allowing one ternary form changes the item-only comparison class. -/

namespace OmegaCodexEschaton.ReadingFClasses
open Derivation FClassDistinctness

def ternaryDelta : List Item := [.newForm 3, .newInst 0 [1, 1, 1]]

def ternaryResult : Regime := ⟨3, [3], [(0, [1, 1, 1])], [], [(1, 2)]⟩

theorem ternary_applies : applyDelta R2F ternaryDelta = some ternaryResult := by decide

theorem ternary_valid : validResponse R2F 1 2 ternaryDelta :=
  validResponse_R2F _ ternaryResult ternary_applies
    ⟨⟨0, [none, some 1, some 1]⟩, by decide, by decide⟩

theorem ternary_item_minimum :
    (ternaryDelta.length, aritySum ternaryDelta) = (2, 3) ∧
    ∀ δ, validResponse R2F 1 2 δ → ternaryDelta.length ≤ δ.length :=
  ⟨rfl, fun _ hv => (ResponsePrices.price_floor rfl rfl hv).1⟩

def catalog : List Regime := [MarkF, DiagF, LinkF, OutF, InF]

theorem catalog_arities (s : Regime) (h : s ∈ catalog) :
    s.forms = [1] ∨ s.forms = [2] := by
  simp [catalog] at h
  rcases h with h | h | h | h | h <;> subst s <;> decide

theorem ternary_outside (s : Regime) (h : s ∈ catalog) :
    ¬ Nonempty (Iso ternaryResult s) := by
  rintro ⟨iso⟩
  have hs := catalog_arities s h
  have hlen : s.forms.length = 1 := by rcases hs with h | h <;> rw [h] <;> rfl
  have hzero := one_form_fmap iso rfl hlen
  have ha := iso.arity 0 (by decide)
  rw [hzero] at ha
  rcases hs with h | h <;> simp [ternaryResult, h] at ha

theorem catalog_not_exhaustive :
    ∃ δ s, δ.length = 2 ∧ validResponse R2F 1 2 δ ∧ applyDelta R2F δ = some s ∧
      ∀ t ∈ catalog, ¬ Nonempty (Iso s t) :=
  ⟨ternaryDelta, ternaryResult, rfl, ternary_valid, ternary_applies, ternary_outside⟩

end OmegaCodexEschaton.ReadingFClasses

#print axioms OmegaCodexEschaton.ReadingFClasses.ternaryDelta
#print axioms OmegaCodexEschaton.ReadingFClasses.ternaryResult
#print axioms OmegaCodexEschaton.ReadingFClasses.ternary_applies
#print axioms OmegaCodexEschaton.ReadingFClasses.ternary_valid
#print axioms OmegaCodexEschaton.ReadingFClasses.ternary_item_minimum
#print axioms OmegaCodexEschaton.ReadingFClasses.catalog
#print axioms OmegaCodexEschaton.ReadingFClasses.catalog_arities
#print axioms OmegaCodexEschaton.ReadingFClasses.ternary_outside
#print axioms OmegaCodexEschaton.ReadingFClasses.catalog_not_exhaustive
