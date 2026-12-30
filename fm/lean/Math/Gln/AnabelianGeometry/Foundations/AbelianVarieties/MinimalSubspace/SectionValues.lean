import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointFieldValueMembership

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ}

theorem fieldOfDefinition_le_of_fixed₂ (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (a : T.M) (ha : T.IsFixedOverSubfield L a) : T.fl a ≤ L := by
  intro x hx
  refine ((Products₂.c0 p K k Ω hp hU).2.1 L hL).2 x fun σ hσ => ?_
  have h0 : σ • a - a ∈ T.Λ := by rw [ha σ hσ, sub_self]; exact T.Λ.zero_mem
  exact hT.o5f a σ h0 x hx

theorem fixedBy_add₃ {T : ThetaVarietyData K Ω} (L : IntermediateField K Ω) {a b : T.M} (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b) :
    T.IsFixedOverSubfield L (a + b) := fun σ hσ => by rw [smul_add, ha σ hσ, hb σ hσ]

theorem val_mem (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (A : T.M) (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A)
    (f : T.M → Ω) (hf : f ∈ T.Sec L n A) (a : T.M) (ha : T.IsFixedOverSubfield L a) : f a ∈ L := by
  obtain ⟨B, hB, hsum, hne⟩ := (Products₂.s0a p K k Ω hp hU h T hT L hL).2.2.2 n A {a} hn hA
  have hne' : T.ThetaTranslateProduct B a ≠ 0 := hne a (Finset.mem_singleton_self a)
  have hq := ((hf B hB hsum).1 a hne').1
  have hq' : f a / T.ThetaTranslateProduct B a ∈ L := by
    have hle : L ⊔ T.fl a ≤ L := sup_le le_rfl (fieldOfDefinition_le_of_fixed₂ hp hU hT L hL a ha)
    exact hle hq
  have hD : T.ThetaTranslateProduct B a ∈ L := by
    unfold ThetaVarietyData.ThetaTranslateProduct
    exact prod_mem fun i _ => (hT.o6a L hL (a + B i) (fixedBy_add₃ L ha (hB i))).1
  have : f a = f a / T.ThetaTranslateProduct B a * T.ThetaTranslateProduct B a := by field_simp
  rw [this]
  exact mul_mem hq' hD

end PointFieldValueMembership

end PadicSections.G.Mv
