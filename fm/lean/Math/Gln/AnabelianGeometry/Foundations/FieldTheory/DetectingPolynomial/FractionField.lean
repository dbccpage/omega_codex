import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.DetectingPolynomial.ConstantSubfield
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinate

open Polynomial

namespace PadicSections
namespace G

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) [CharP D.Om p] (l : ℕ)
  (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (m b : ℕ)

noncomputable def levelPolynomialEval : Polynomial (levelConstantField D l m b) →+* HE.RatFuncZModClosure p :=
  eval₂RingHom (levelConstantEmbedding D l e1 he1 m b) (HE.cX p)

theorem levelPolynomialEval_apply (f : Polynomial (levelConstantField D l m b)) :
    levelPolynomialEval D l e1 he1 m b f = f.eval₂ (levelConstantEmbedding D l e1 he1 m b) (HE.cX p) := rfl

theorem levelPolynomialEval_injective : Function.Injective (levelPolynomialEval D l e1 he1 m b) := by
  set e := levelConstantEmbedding D l e1 he1 m b
  have htr : Transcendental e.fieldRange (HE.cX p) :=
    transcendental_X_of_subset_kSet p e.fieldRange (fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact levelConstantEmbedding_k D l e1 he1 m b y)
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : aeval (HE.cX p) (f.map e.rangeRestrictField) = 0 := by
    rw [aeval_def, eval₂_map]
    exact hf
  have h2 : f.map e.rangeRestrictField = 0 := by
    by_contra hne
    exact htr ⟨_, hne, h1⟩
  exact (Polynomial.map_eq_zero_iff e.rangeRestrictField.injective).1 h2

noncomputable def levelRationalField : IntermediateField (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) :=
  IntermediateField.adjoin _ (e1 '' HE.LevelConstants p l D m b)

theorem levelPolynomialEval_mem_levelRationalField (f : Polynomial (levelConstantField D l m b)) :
    levelPolynomialEval D l e1 he1 m b f ∈ levelRationalField D l e1 m b := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [levelPolynomialEval_apply, eval₂_C]
    exact IntermediateField.subset_adjoin _ _ ⟨a, a.2, rfl⟩
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n a _ =>
    rw [map_mul, map_pow]
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [levelPolynomialEval_apply, eval₂_C]
      exact IntermediateField.subset_adjoin _ _ ⟨a, a.2, rfl⟩
    · rw [levelPolynomialEval_apply, eval₂_X]
      exact IntermediateField.algebraMap_mem _ _

noncomputable def levelPolynomialToRationalField :
    Polynomial (levelConstantField D l m b) →+* levelRationalField D l e1 m b :=
  (levelPolynomialEval D l e1 he1 m b).codRestrict _ (levelPolynomialEval_mem_levelRationalField D l e1 he1 m b)

theorem levelPolynomialToRationalField_coe (f : Polynomial (levelConstantField D l m b)) :
    (levelPolynomialToRationalField D l e1 he1 m b f : HE.RatFuncZModClosure p) = levelPolynomialEval D l e1 he1 m b f := rfl

theorem polynomial_mem_closure_range_levelPolynomialEval (q : Polynomial (ZMod p)) :
    algebraMap (Polynomial (ZMod p)) (HE.RatFuncZModClosure p) q ∈
      Subfield.closure (Set.range (levelPolynomialEval D l e1 he1 m b)) := by
  have hC : ∀ a : ZMod p, algebraMap (Polynomial (ZMod p)) (HE.RatFuncZModClosure p) (C a) ∈
      Subfield.closure (Set.range (levelPolynomialEval D l e1 he1 m b)) := fun a => by
    rw [← Polynomial.algebraMap_eq (R := ZMod p), ← IsScalarTower.algebraMap_apply,
      ← ZMod.natCast_zmod_val a, map_natCast]
    exact natCast_mem _ _
  induction q using Polynomial.induction_on with
  | C a => exact hC a
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n a _ =>
    rw [map_mul, map_pow]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact hC a
    · refine Subfield.subset_closure ⟨X, ?_⟩
      rw [levelPolynomialEval_apply, eval₂_X, HE.cX,
        IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p),
        RatFunc.algebraMap_X]

theorem ratFunc_mem_closure_range_levelPolynomialEval (r : RatFunc (ZMod p)) :
    algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) r ∈
      Subfield.closure (Set.range (levelPolynomialEval D l e1 he1 m b)) := by
  rw [← RatFunc.num_div_denom r, map_div₀,
    ← IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p),
    ← IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)]
  exact div_mem (polynomial_mem_closure_range_levelPolynomialEval D l e1 he1 m b _) (polynomial_mem_closure_range_levelPolynomialEval D l e1 he1 m b _)

@[instance_reducible] noncomputable def levelRationalFieldAlgebra : Algebra (Polynomial (levelConstantField D l m b)) (levelRationalField D l e1 m b) :=
  (levelPolynomialToRationalField D l e1 he1 m b).toAlgebra

theorem levelPolynomial_frac :
    letI := levelRationalFieldAlgebra D l e1 he1 m b
    IsFractionRing (Polynomial (levelConstantField D l m b)) (levelRationalField D l e1 m b) := by
  letI := levelRationalFieldAlgebra D l e1 he1 m b
  have hinj : Function.Injective (algebraMap (Polynomial (levelConstantField D l m b))
      (levelRationalField D l e1 m b)) := fun x y h =>
    levelPolynomialEval_injective D l e1 he1 m b (congrArg Subtype.val h)
  haveI : FaithfulSMul (Polynomial (levelConstantField D l m b)) (levelRationalField D l e1 m b) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  refine IsFractionRing.of_field _ _ fun z => ?_
  set Cl := Subfield.closure (Set.range (levelPolynomialEval D l e1 he1 m b))
  have hle : levelRationalField D l e1 m b ≤ Cl.toIntermediateField (ratFunc_mem_closure_range_levelPolynomialEval D l e1 he1 m b) := by
    rw [levelRationalField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    refine Subfield.subset_closure ⟨Polynomial.C ⟨s, hs⟩, ?_⟩
    rw [levelPolynomialEval_apply, eval₂_C]
    rfl
  have hz : (z : HE.RatFuncZModClosure p) ∈ Cl := hle z.2
  obtain ⟨y, hy, w, hw, hyw⟩ := Subfield.mem_closure_iff.1 hz
  have hR : Subring.closure (Set.range (levelPolynomialEval D l e1 he1 m b)) =
      (levelPolynomialEval D l e1 he1 m b).range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hR] at hy hw
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨x', rfl⟩ := hw
  refine ⟨x, x', Subtype.ext ?_⟩
  rw [IntermediateField.coe_div]
  exact hyw.symm

end G
end PadicSections
