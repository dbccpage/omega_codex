import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.Constants

noncomputable section

namespace PadicSections
namespace G

open HE Polynomial

variable {K : Type} [Field K] {p : ℕ}

theorem mem_kSet_iff_isAlgebraic (hp : p.Prime) [Fact p.Prime] [CharP (Cl K) p] [Algebra (ZMod p) (Cl K)]
    (x : Cl K) :
    x ∈ kSet (K := K) p ↔ IsAlgebraic (ZMod p) x := by
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (by omega)
      hp.one_lt, ?_⟩
    simp [h]
  · intro h
    have hi := h.isIntegral
    have hfd : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {x}) :=
      IntermediateField.adjoin.finiteDimensional hi
    have : Finite (IntermediateField.adjoin (ZMod p) {x}) := Module.finite_of_finite (ZMod p)
    letI := Fintype.ofFinite (IntermediateField.adjoin (ZMod p) {x})
    set a : IntermediateField.adjoin (ZMod p) {x} := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
    have h1 := FiniteField.pow_card a
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at h1
    refine ⟨Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {x}),
      Module.finrank_pos, ?_⟩
    have h2 := congrArg Subtype.val h1
    simpa [a] using h2

theorem closureConstantField_eq_algebraicClosure (hp : p.Prime) [Fact p.Prime] [CharP (Cl K) p] [Algebra (ZMod p) (Cl K)] :
    ClosureConstantField (K := K) p = (algebraicClosure (ZMod p) (Cl K)).toSubfield := by
  apply le_antisymm
  · refine Subfield.closure_le.2 fun x hx => ?_
    exact mem_algebraicClosure_iff.2 ((mem_kSet_iff_isAlgebraic hp x).1 hx)
  · intro x hx
    exact Subfield.subset_closure ((mem_kSet_iff_isAlgebraic hp x).2 (mem_algebraicClosure_iff.1 hx))

theorem isAlgClosed_closureConstantField (hp : p.Prime) [CharP (Cl K) p] : IsAlgClosed (ClosureConstantField (K := K) p) := by
  have := Fact.mk hp
  letI := ZMod.algebra (Cl K) p
  have e := RingEquiv.subfieldCongr (closureConstantField_eq_algebraicClosure (K := K) hp)
  have : IsAlgClosed (algebraicClosure (ZMod p) (Cl K)) := IsAlgClosure.isAlgClosed (ZMod p)
  exact IsAlgClosed.of_ringEquiv _ _ e.symm

end G
end PadicSections

end
