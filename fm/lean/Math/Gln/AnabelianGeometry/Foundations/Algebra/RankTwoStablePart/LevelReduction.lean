import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def IteratePsiToLevelOne (Md : Model W p Sg) : ∀ j, Md.A (j + 1) → Md.A 1
  | 0, x => x
  | j + 1, x => IteratePsiToLevelOne Md j (Md.ps (j + 1) x)

def QuotPowReduction (W : Type) [CommRing W] (p : W) (j : ℕ) : PowerQuotientRing W p (j + 1) →+* PowerQuotientRing W p 1 :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p (by omega : 1 ≤ j + 1)))

theorem quotPowReduction_mk (j : ℕ) (a : W) :
    QuotPowReduction W p j (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

theorem quotPowReduction_succ (j : ℕ) (c : PowerQuotientRing W p (j + 1 + 1)) :
    QuotPowReduction W p j (red W p (j + 1) c) = QuotPowReduction W p (j + 1) c := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  rfl

variable (Md : Model W p Sg)

theorem iteratePsiToLevelOne_smul (hA : Md.IsNonemptyWordModel) : ∀ j (c : PowerQuotientRing W p (j + 1)) (x : Md.A (j + 1)),
    IteratePsiToLevelOne Md j (c • x) = QuotPowReduction W p j c • IteratePsiToLevelOne Md j x
  | 0, c, x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    rfl
  | j + 1, c, x => by
    show IteratePsiToLevelOne Md j (Md.ps (j + 1) (c • x)) = _
    rw [hA.2.2.2.1, iteratePsiToLevelOne_smul hA j, quotPowReduction_succ]
    rfl

theorem iteratePsiToLevelOne_add : ∀ j (x y : Md.A (j + 1)),
    IteratePsiToLevelOne Md j (x + y) = IteratePsiToLevelOne Md j x + IteratePsiToLevelOne Md j y
  | 0, x, y => rfl
  | j + 1, x, y => by
    show IteratePsiToLevelOne Md j (Md.ps (j + 1) (x + y)) = _
    rw [map_add, iteratePsiToLevelOne_add j]
    rfl

theorem iteratePsi_letterOperator (hA : Md.IsNonemptyWordModel) (d : Sg) : ∀ j (x : Md.A (j + 1)),
    IteratePsiToLevelOne Md j (Md.T d (j + 1) x) = Md.T d 1 (IteratePsiToLevelOne Md j x)
  | 0, x => rfl
  | j + 1, x => by
    show IteratePsiToLevelOne Md j (Md.ps (j + 1) (Md.T d (j + 1 + 1) x)) = _
    rw [hA.2.2.2.2.1, iteratePsi_letterOperator hA d j]
    rfl

theorem iteratePsiToLevelOne_twoAdicTraceWeights (hA : Md.IsNonemptyWordModel) (j : ℕ) (u : List Sg) : ∀ x : Md.A (j + 1),
    IteratePsiToLevelOne Md j (Md.ModelWordOperator (j + 1) u x) = Md.ModelWordOperator 1 u (IteratePsiToLevelOne Md j x) := by
  unfold Model.ModelWordOperator
  induction u using List.reverseRecOn with
  | nil => intro x; rfl
  | append_singleton u d ih =>
    intro x
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Module.End.mul_apply]
    rw [iteratePsi_letterOperator Md hA d j, ih]

end Hzk
end G
end PadicSections
