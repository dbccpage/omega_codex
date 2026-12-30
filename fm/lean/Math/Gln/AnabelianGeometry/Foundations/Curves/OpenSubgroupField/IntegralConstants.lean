import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois

noncomputable section
namespace PadicSections
namespace G

theorem mem_constSet_of_isIntegral_int {ka Om : Type} [Field ka] [Finite ka] [Field Om]
    [CharP Om (ringChar ka)] (x : Om) (hx : IsIntegral ℤ x) : x ∈ constSet ka Om := by
  have := Fintype.ofFinite ka
  obtain ⟨f, hp, hq⟩ := FiniteField.card ka (ringChar ka)
  haveI : Fact (ringChar ka).Prime := ⟨hp⟩
  letI : Algebra (ZMod (ringChar ka)) Om := ZMod.algebra Om (ringChar ka)
  have hx' : IsIntegral (ZMod (ringChar ka)) x := hx.tower_top
  haveI : FiniteDimensional (ZMod (ringChar ka)) (IntermediateField.adjoin (ZMod (ringChar ka)) {x}) :=
    IntermediateField.adjoin.finiteDimensional hx'
  haveI : Finite (IntermediateField.adjoin (ZMod (ringChar ka)) {x}) :=
    Module.finite_of_finite (ZMod (ringChar ka))
  have := Fintype.ofFinite (IntermediateField.adjoin (ZMod (ringChar ka)) {x})
  have hE : Fintype.card (IntermediateField.adjoin (ZMod (ringChar ka)) {x}) =
      ringChar ka ^ Module.finrank (ZMod (ringChar ka)) (IntermediateField.adjoin (ZMod (ringChar ka)) {x}) := by
    rw [Module.card_eq_pow_finrank (K := ZMod (ringChar ka)), ZMod.card]
  have hd : 0 < Module.finrank (ZMod (ringChar ka)) (IntermediateField.adjoin (ZMod (ringChar ka)) {x}) :=
    Module.finrank_pos
  refine ⟨_, hd, ?_⟩
  have h1 := FiniteField.pow_card_pow (K := IntermediateField.adjoin (ZMod (ringChar ka)) {x}) (f : ℕ)
    ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  rw [hE] at h1
  rw [Nat.card_eq_fintype_card, hq, ← pow_mul, mul_comm, pow_mul]
  simpa using congrArg Subtype.val h1

end G
end PadicSections
