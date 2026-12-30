import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.GaloisFixedField
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k k1 : Type} [Field k] [Field k1]

theorem transcendental_of_mem_closure_constants_union [IsAlgClosed k] (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) : isTranscendentalVia (towerConstantsHom l b) z :=
  isTranscendentalVia_of (towerConstantsHom l b) z (tM l b) (by rwa [towerConstantsHom_range]) (param_not_mem_range_constantsHom l b)

theorem lineCoverFixingSubgroup_sub (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) :
    (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).toSubfield =
      Subfield.closure (Set.range (towerConstantsHom l b) ∪ {z}) := by
  rw [lineCoverFixingSubgroup_fixed]; exact lineCoverField_sub l b z ht

def ratFuncEquivFixedField [IsAlgClosed k] (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) :
    RatFunc k1 ≃+* towerLayerField (lineCoverFixingSubgroup l b z) :=
  ratFuncEquivGeneratedSubfield (towerConstantsHom l b) th z (transcendental_of_mem_closure_constants_union l b z ht) _ (lineCoverFixingSubgroup_sub l b z ht)

variable [IsAlgClosed k] (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))

theorem ratFuncEquivFixedField_val (f : RatFunc k1) :
    ((ratFuncEquivFixedField l b th z ht f : towerLayerField (lineCoverFixingSubgroup l b z)) : MarkedLineTower l b) =
      twistedRatFuncEvalHom (towerConstantsHom l b) th z (transcendental_of_mem_closure_constants_union l b z ht) f := rfl

theorem ratFuncEquivFixedField_X : ((ratFuncEquivFixedField l b th z ht RatFunc.X : towerLayerField (lineCoverFixingSubgroup l b z)) : MarkedLineTower l b) = z := by
  rw [ratFuncEquivFixedField_val, twistedRatFuncEvalHom_X]

theorem ratFuncEquivFixedField_C (c : k1) :
    ((ratFuncEquivFixedField l b th z ht (algebraMap k1 (RatFunc k1) c) : towerLayerField (lineCoverFixingSubgroup l b z)) : MarkedLineTower l b) =
      cM l b (th c) := by
  rw [ratFuncEquivFixedField_val, twistedRatFuncEvalHom_C]; rfl

theorem fieldIso_hk :
    letI := layerConstantAlgebra (lineCoverFixingSubgroup l b z)
    ∀ c, ratFuncEquivFixedField l b th z ht (algebraMap k1 (RatFunc k1) c) =
      algebraMap k (towerLayerField (lineCoverFixingSubgroup l b z)) (th c) := by
  intro c
  apply Subtype.ext
  rw [ratFuncEquivFixedField_C]
  rfl

omit [IsAlgClosed k] in
theorem coverOfLine_isScalarTower :
    letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
    IsScalarTower (RatFunc k) (towerLayerField (lineCoverFixingSubgroup l b z)) (AlgebraicClosure (RatFunc k)) := by
  letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

set_option synthInstance.maxHeartbeats 200000 in
omit [IsAlgClosed k] in
theorem coverOfLine_isAlgClosure :
    letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
    IsAlgClosure (towerLayerField (lineCoverFixingSubgroup l b z)) (AlgebraicClosure (RatFunc k)) := by
  letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
  refine ⟨inferInstance, ⟨fun a => ?_⟩⟩
  obtain ⟨p, hp0, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) a
  have hc : (algebraMap (towerLayerField (lineCoverFixingSubgroup l b z)) (AlgebraicClosure (RatFunc k))).comp
      (algebraMap (RatFunc k) (towerLayerField (lineCoverFixingSubgroup l b z))) =
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) := RingHom.ext fun _ => rfl
  refine ⟨p.map (algebraMap (RatFunc k) (towerLayerField (lineCoverFixingSubgroup l b z))), Polynomial.map_ne_zero hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
  exact hpa

set_option synthInstance.maxHeartbeats 200000 in
def lineCoverAlgClosureEquiv (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) : AlgebraicClosure (RatFunc k1) ≃+* AlgebraicClosure (RatFunc k) :=
  letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
  haveI := coverOfLine_isAlgClosure l b z
  IsAlgClosure.equivOfEquiv (AlgebraicClosure (RatFunc k1)) (AlgebraicClosure (RatFunc k))
    (ratFuncEquivFixedField l b th z ht)

set_option synthInstance.maxHeartbeats 200000 in
theorem closureIso_hA :
    letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
    ∀ x, lineCoverAlgClosureEquiv l b th z ht (algebraMap (RatFunc k1) (AlgebraicClosure (RatFunc k1)) x) =
      algebraMap (towerLayerField (lineCoverFixingSubgroup l b z)) (AlgebraicClosure (RatFunc k)) (ratFuncEquivFixedField l b th z ht x) := by
  letI := layerAmbientAlgebra (lineCoverFixingSubgroup l b z)
  haveI := coverOfLine_isAlgClosure l b z
  intro x
  exact IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
