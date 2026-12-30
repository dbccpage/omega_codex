import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.UniformizerDescent
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem place_lift_constantFieldCompositum (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (K1 : IntermediateField K (HE.Cl K)) (h1 : K1 ≤ ConstantFieldCompositum₃ ka K) {ka1 : Type} [Field ka1]
    [Algebra ka1 K1] (Q : B.HPlace ka1 K1) :
    letI := constantExtensionAlgebra ka K
    ∃ Wb : B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K), Wb.1.comap (IntermediateField.inclusion h1).toRingHom = Q.1 := by
  letI := constantExtensionAlgebra ka K
  letI : Algebra K1 (ConstantFieldCompositum₃ ka K) := (IntermediateField.inclusion h1).toRingHom.toAlgebra
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₃ (E := K1) (L := ConstantFieldCompositum₃ ka K) Q.1
  have hW' : W.comap (IntermediateField.inclusion h1).toRingHom = Q.1 := hW
  refine ⟨⟨W, fun c => constantInConstExt_mem_valuationSubring W c, fun h => Q.2.2 ?_⟩, hW'⟩
  rw [← hW', h]
  ext z
  simp

theorem divisor_relation_descent_constantExtension (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (K1 : IntermediateField K (HE.Cl K))
    (h1 : K1 ≤ ConstantFieldCompositum₃ ka K) {ka1 : Type} [Field ka1] [Finite ka1] [Algebra ka1 K1]
    (hK1 : B.IsFunField ka1 K1) (n : ℕ) (P P' : B.HPlace ka1 K1)
    (Pb Pb' : letI := constantExtensionAlgebra ka K; B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    (hP : Pb.1.comap (IntermediateField.inclusion h1).toRingHom = P.1)
    (hP' : Pb'.1.comap (IntermediateField.inclusion h1).toRingHom = P'.1)
    (E Db : letI := constantExtensionAlgebra ka K; B.HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) (b : K1) (hb : b ≠ 0)
    (hDb : letI := constantExtensionAlgebra ka K;
      B.IsDivOf (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) ((IntermediateField.inclusion h1).toRingHom b) Db)
    (hrel : Finsupp.single Pb 1 - Finsupp.single Pb' 1 = (n : ℤ) • E + Db) :
    ∃ (D Da : B.HDiv ka1 K1) (a : K1), a ≠ 0 ∧ B.IsDivOf ka1 K1 a Da ∧
      Finsupp.single P 1 - Finsupp.single P' 1 = (n : ℤ) • D + Da := by
  letI := constantExtensionAlgebra ka K
  by_cases hPP : P = P'
  · subst hPP
    exact ⟨0, 0, 1, one_ne_zero, fun V t _ => by simp, by simp⟩
  have hl := fun Q : B.HPlace ka1 K1 => place_lift_constantFieldCompositum ka K K1 h1 Q
  choose L0 hL0 using hl
  let L : B.HPlace ka1 K1 → B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) := fun Q =>
    if Q = P then Pb else if Q = P' then Pb' else L0 Q
  have hL : ∀ Q, (L Q).1.comap (IntermediateField.inclusion h1).toRingHom = Q.1 := by
    intro Q
    simp only [L]
    split_ifs with h h'
    · rw [h]; exact hP
    · rw [h']; exact hP'
    · exact hL0 Q
  have hLinj : Function.Injective L := fun Q Q' h => Subtype.ext (by rw [← hL Q, ← hL Q', h])
  have hLP : L P = Pb := by simp [L]
  have hLP' : L P' = Pb' := by simp [L, Ne.symm hPP]
  obtain ⟨Da, hDa⟩ := (base_holds ka1 K1 hK1).2.2.2.2.1 b hb
  refine ⟨Finsupp.comapDomain L E hLinj.injOn, Da, b, hb, hDa, ?_⟩
  ext Q
  have hq := congrArg (fun F => F (L Q)) hrel
  have hord := order_descent_constantExtension p hp ka K hK K1 h1 Q (L Q) (hL Q) b Da hDa Db hDb
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hq ⊢
  rw [Finsupp.comapDomain_apply, hord]
  have e1 : Finsupp.single Pb (1 : ℤ) (L Q) = Finsupp.single P (1 : ℤ) Q := by
    rw [Finsupp.single_apply, Finsupp.single_apply, ← hLP, hLinj.eq_iff]
  have e2 : Finsupp.single Pb' (1 : ℤ) (L Q) = Finsupp.single P' (1 : ℤ) Q := by
    rw [Finsupp.single_apply, Finsupp.single_apply, ← hLP', hLinj.eq_iff]
  rw [← e1, ← e2]
  exact hq

end FunctionFieldLFunctionRoots
end G
end PadicSections
