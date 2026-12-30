import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Polynomial

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

def commonFixedSubfield : Subfield (MarkedLineTower l a) where
  carrier := {w | ∀ e : TowerAutPairGroup l a, e.1.2 w = w}
  mul_mem' := by
    intro x y hx hy e
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, hx e, hy e]
  one_mem' := fun e => map_one _
  add_mem' := by
    intro x y hx hy e
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hx e, hy e]
  zero_mem' := fun e => map_zero _
  neg_mem' := by
    intro x hx e
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, hx e]
  inv_mem' := by
    intro x hx e
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv₀, hx e]

def constantsToTower : HE.Cl K →+* MarkedLineTower l a :=
  (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp (algebraMap (HE.Cl K) (RatFunc (HE.Cl K)))

theorem constantsToTower_mem_commonFixedSubfield (k : K) :
    constantsToTower l a (algebraMap K (HE.Cl K) k) ∈ commonFixedSubfield l a := by
  intro e
  show e.1.2 (cM l a _) = cM l a _
  rw [e.2.2, AlgEquiv.commutes]

theorem tM_mem_commonFixedSubfield : tM l a ∈ commonFixedSubfield l a := fun e => e.2.1

def baseToFixedSubfield : K →+* commonFixedSubfield l a :=
  ((constantsToTower l a).comp (algebraMap K (HE.Cl K))).codRestrict (commonFixedSubfield l a) (constantsToTower_mem_commonFixedSubfield l a)

abbrev algebraicClosureOfFixedSubfield : IntermediateField (commonFixedSubfield l a) (MarkedLineTower l a) :=
  algebraicClosure (commonFixedSubfield l a) (MarkedLineTower l a)

theorem constantsToTower_mem_algebraicClosureOfFixedSubfield (c : HE.Cl K) : constantsToTower l a c ∈ algebraicClosureOfFixedSubfield l a := by
  rw [mem_algebraicClosure_iff]
  obtain ⟨q, hq, hqc⟩ := (Algebra.IsAlgebraic.isAlgebraic c : IsAlgebraic K c)
  refine ⟨q.map (baseToFixedSubfield l a), (Polynomial.map_ne_zero_iff (baseToFixedSubfield l a).injective).2 hq, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap (commonFixedSubfield l a) (MarkedLineTower l a)).comp (baseToFixedSubfield l a) =
      (constantsToTower l a).comp (algebraMap K (HE.Cl K)) := RingHom.ext fun _ => rfl
  rw [this, ← hom_eval₂, ← aeval_def, hqc, map_zero]

theorem tM_mem_algebraicClosureOfFixedSubfield : tM l a ∈ algebraicClosureOfFixedSubfield l a := by
  rw [mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨tM l a, tM_mem_commonFixedSubfield l a⟩ : commonFixedSubfield l a)

theorem algebraMap_mem_algebraicClosureOfFixedSubfield (f : RatFunc (HE.Cl K)) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f ∈ algebraicClosureOfFixedSubfield l a := by
  have hP : ∀ P : (HE.Cl K)[X],
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (algebraMap _ _ P) ∈ algebraicClosureOfFixedSubfield l a := by
    intro P
    induction P using Polynomial.induction_on with
    | C c =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact constantsToTower_mem_algebraicClosureOfFixedSubfield l a c
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | monomial k c h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem h ?_
      rw [RatFunc.algebraMap_X]
      exact tM_mem_algebraicClosureOfFixedSubfield l a
  rw [← RatFunc.num_div_denom f, map_div₀]
  exact div_mem (hP _) (hP _)

set_option synthInstance.maxHeartbeats 400000 in
theorem isAlgebraic_commonFixedSubfield (z : MarkedLineTower l a) : IsAlgebraic (commonFixedSubfield l a) z := by
  have hz : IsAlgebraic (RatFunc (HE.Cl K)) z :=
    (IntermediateField.isAlgebraic_iff).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨P, hP, hPz⟩ := hz
  let ρ : RatFunc (HE.Cl K) →+* algebraicClosureOfFixedSubfield l a :=
    (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).codRestrict (algebraicClosureOfFixedSubfield l a) (algebraMap_mem_algebraicClosureOfFixedSubfield l a)
  have hL : IsAlgebraic (algebraicClosureOfFixedSubfield l a) z := by
    refine ⟨P.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).2 hP, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap (algebraicClosureOfFixedSubfield l a) (MarkedLineTower l a)).comp ρ = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) :=
      RingHom.ext fun _ => rfl
    rw [this, ← aeval_def, hPz]
  exact IsAlgebraic.restrictScalars (A := MarkedLineTower l a) (S := algebraicClosureOfFixedSubfield l a) (commonFixedSubfield l a) hL

theorem exists_finite_orbit_towerAutPairGroup : ∃ t : MarkedLineTower l a → Set (MarkedLineTower l a), (∀ z, (t z).Finite) ∧
    ∀ e : TowerAutPairGroup l a, ∀ z, e.1.2 z ∈ t z ∧ e.1.2.symm z ∈ t z := by
  have key : ∀ (e : TowerAutPairGroup l a) (z : MarkedLineTower l a),
      IsRoot ((minpoly (commonFixedSubfield l a) z).map (algebraMap (commonFixedSubfield l a) (MarkedLineTower l a))) (e.1.2 z) := by
    intro e z
    have he : (e.1.2 : MarkedLineTower l a →+* MarkedLineTower l a).comp (algebraMap (commonFixedSubfield l a) (MarkedLineTower l a)) =
        algebraMap (commonFixedSubfield l a) (MarkedLineTower l a) := RingHom.ext fun w => w.2 e
    have h1 := hom_eval₂ (minpoly (commonFixedSubfield l a) z) (algebraMap (commonFixedSubfield l a) (MarkedLineTower l a))
      (e.1.2 : MarkedLineTower l a →+* MarkedLineTower l a) z
    rw [he] at h1
    rw [IsRoot, eval_map]
    calc _ = (e.1.2 : MarkedLineTower l a →+* MarkedLineTower l a)
          ((minpoly (commonFixedSubfield l a) z).eval₂ (algebraMap (commonFixedSubfield l a) (MarkedLineTower l a)) z) := h1.symm
      _ = 0 := by rw [← aeval_def, minpoly.aeval, map_zero]
  refine ⟨fun z => {w | IsRoot ((minpoly (commonFixedSubfield l a) z).map
      (algebraMap (commonFixedSubfield l a) (MarkedLineTower l a))) w},
    fun z => finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff
      (algebraMap (commonFixedSubfield l a) (MarkedLineTower l a)).injective).2
      (minpoly.ne_zero (isAlgebraic_commonFixedSubfield l a z).isIntegral)), fun e z => ⟨key e z, key e⁻¹ z⟩⟩

end HR
end G
end PadicSections
