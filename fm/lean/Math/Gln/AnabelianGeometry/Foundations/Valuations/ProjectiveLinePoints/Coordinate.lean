import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ProjectiveLinePoints.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.FrobeniusFiniteOrbits
import Gln.AnabelianGeometry.Foundations.Valuations.ProjectiveLinePoints.Residues

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem ratFunc_coordinate_of_mem_closureConstantField (p : ℕ) [Fact p.Prime] (c : HE.Cl (RatFunc (ZMod p)))
    (hc : c ∈ ClosureConstantField (K := RatFunc (ZMod p)) p) : c ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  rw [closureConstantField_eq_algebraicClosure (Fact.out : p.Prime)] at hc
  exact (mem_kSet_iff_isAlgebraic (Fact.out : p.Prime) c).2 (mem_algebraicClosure_iff.1 hc)

theorem closureConstantField_le₃ (p : ℕ) [Fact p.Prime] :
    ClosureConstantField (K := RatFunc (ZMod p)) p ≤ (HE.kz (F := ZMod p) p).toSubfield :=
  Subfield.closure_le.mpr fun _ hx => IntermediateField.subset_adjoin _ _ hx

def ConstantsToRatFuncExtension (p : ℕ) [Fact p.Prime] :
    ClosureConstantField (K := RatFunc (ZMod p)) p →+* HE.kz (F := ZMod p) p where
  toFun c := ⟨c, closureConstantField_le₃ p c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def RatFuncExtensionConstantAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (ClosureConstantField (K := RatFunc (ZMod p)) p) (HE.kz (F := ZMod p) p) :=
  (ConstantsToRatFuncExtension p).toAlgebra

theorem isAlgClosed_closureConstantField₂ (p : ℕ) [Fact p.Prime] : IsAlgClosed (ClosureConstantField (K := RatFunc (ZMod p)) p) :=
  (finiteExtensionHasFrobenius_holds p (HE.kz (F := ZMod p) p) le_rfl (by rw [IntermediateField.relfinrank_self]; exact one_pos)
    (closureConstantField_le₃ p)).1

theorem closureConstantField_mem_valuationSubring (p : ℕ) [Fact p.Prime] (V : ValuationSubring (HE.kz (F := ZMod p) p))
    (c : ClosureConstantField (K := RatFunc (ZMod p)) p) : ConstantsToRatFuncExtension p c ∈ V := by
  obtain ⟨n, hn, h⟩ := ratFunc_coordinate_of_mem_closureConstantField p c c.2
  have h2 : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have he : (ConstantsToRatFuncExtension p c) ^ (p ^ n) = ConstantsToRatFuncExtension p c := Subtype.ext h
  rw [← V.valuation_le_one_iff]
  by_contra hlt
  push Not at hlt
  have h1 : V.valuation (ConstantsToRatFuncExtension p c) ^ 1 < V.valuation (ConstantsToRatFuncExtension p c) ^ (p ^ n) :=
    pow_lt_pow_right₀ hlt (by omega)
  rw [pow_one, ← map_pow, he] at h1
  exact lt_irrefl _ h1

def RatFuncExtensionVariable (p : ℕ) [Fact p.Prime] : HE.kz (F := ZMod p) p :=
  ⟨HE.ratFuncVariableInClosure (F := ZMod p), IntermediateField.algebraMap_mem _ _⟩

theorem kz_generated_over_closureConstantField (p : ℕ) [Fact p.Prime] :
    letI := RatFuncExtensionConstantAlgebra p
    ∀ z : HE.kz (F := ZMod p) p, z ∈ (ClosureConstantField (K := RatFunc (ZMod p)) p)⟮RatFuncExtensionVariable p⟯ := by
  letI := RatFuncExtensionConstantAlgebra p
  let T : Subfield (HE.Cl (RatFunc (ZMod p))) :=
    ((ClosureConstantField (K := RatFunc (ZMod p)) p)⟮RatFuncExtensionVariable p⟯).toSubfield.map
      (HE.kz (F := ZMod p) p).val.toRingHom
  have hconst : ∀ y ∈ ClosureConstantField (K := RatFunc (ZMod p)) p, y ∈ T := fun y hy =>
    Subfield.mem_map.mpr ⟨ConstantsToRatFuncExtension p ⟨y, hy⟩,
      IntermediateField.algebraMap_mem ((ClosureConstantField (K := RatFunc (ZMod p)) p)⟮RatFuncExtensionVariable p⟯) ⟨y, hy⟩, rfl⟩
  have hXT : HE.ratFuncVariableInClosure (F := ZMod p) ∈ T :=
    Subfield.mem_map.mpr ⟨RatFuncExtensionVariable p, mem_adjoin_simple_self _ _, rfl⟩
  have hpoly : ∀ P : Polynomial (ZMod p),
      algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) P) ∈ T := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
      refine mul_mem (hconst _ (Subfield.subset_closure ⟨1, le_rfl, ?_⟩)) (pow_mem hXT n)
      rw [pow_one, ← map_pow, ← map_pow, ← Polynomial.C_pow, ZMod.pow_card]
  have hS : ∀ r : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) r ∈ T := by
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact div_mem (hpoly _) (hpoly _)
  have hle : HE.kz (F := ZMod p) p ≤ T.toIntermediateField hS :=
    IntermediateField.adjoin_le_iff.mpr fun y hy => hconst y (Subfield.subset_closure hy)
  intro z
  obtain ⟨w, hw, hwz⟩ := Subfield.mem_map.mp (hle z.2)
  have hwz' : w = z := Subtype.ext hwz
  exact hwz' ▸ hw

theorem ratFunc_coordinate_closureConstantField_aux (p : ℕ) [Fact p.Prime] (c : ClosureConstantField (K := RatFunc (ZMod p)) p) :
    RatFuncExtensionVariable p ≠ ConstantsToRatFuncExtension p c := by
  intro e
  have h1 : (HE.ratFuncVariableInClosure (F := ZMod p) : HE.Cl (RatFunc (ZMod p))) = (c : HE.Cl (RatFunc (ZMod p))) :=
    congrArg Subtype.val e
  obtain ⟨n, hn, h⟩ := ratFunc_coordinate_of_mem_closureConstantField p c c.2
  rw [← h1] at h
  have h3 : (RatFunc.X : RatFunc (ZMod p)) ^ (p ^ n) = RatFunc.X :=
    (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective (by rw [map_pow]; exact h)
  rw [← RatFunc.algebraMap_X, ← map_pow] at h3
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective (ZMod p) h3)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h4
  have h2 : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  omega

theorem two_point_coordinate_function : TwoPointCoordinateFunction := by
  intro p _ V1 V2 h1 h2 hne
  letI := RatFuncExtensionConstantAlgebra p
  haveI := isAlgClosed_closureConstantField₂ p
  obtain ⟨h, hc, hu, hU⟩ := exists_coordinate_separating_valuationSubrings (closureConstantField_mem_valuationSubring p) (RatFuncExtensionVariable p) (kz_generated_over_closureConstantField p)
    (ratFunc_coordinate_closureConstantField_aux p) V1 V2 h1 h2 hne
  refine ⟨h, ?_, hu, ?_⟩
  · intro hh
    exact hc ⟨h, Subfield.subset_closure hh⟩ (Subtype.ext rfl)
  · intro V V' _ _ _ _ c hck hv hv'
    have hce : c = ConstantsToRatFuncExtension p ⟨c, Subfield.subset_closure hck⟩ := Subtype.ext rfl
    rw [hce] at hv hv'
    exact hU V V' _ hv hv'

end G
end PadicSections
