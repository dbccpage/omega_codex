import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.MobiusTransformation

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace ThreePointRigidity

open B Polynomial

variable {k : Type} [Field k]

theorem all_mem (T : Subfield (RatFunc k)) (hC : ∀ c : k, algebraMap k (RatFunc k) c ∈ T)
    (hX : (RatFunc.X : RatFunc k) ∈ T) (z : RatFunc k) : z ∈ T := by
  have hp : ∀ q : k[X], algebraMap k[X] (RatFunc k) q ∈ T := by
    intro q
    induction q using Polynomial.induction_on with
    | C c => rw [RatFunc.algebraMap_C]; exact hC c
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact T.mul_mem h hX
  rw [← RatFunc.num_div_denom z]
  exact T.div_mem (hp _) (hp _)

theorem lt_iff (V : HPlace k (RatFunc k)) (σ : RatFunc k ≃+* RatFunc k)
    (hk : ∀ x, σ x ∈ V.1 ↔ x ∈ V.1) (x : RatFunc k) :
    V.1.valuation (σ x) < 1 ↔ V.1.valuation x < 1 := by
  rw [RatFuncPlaceTransport.val_lt_iff, RatFuncPlaceTransport.val_lt_iff, ← map_inv₀, hk]
  simp

theorem gt_iff (V : HPlace k (RatFunc k)) (σ : RatFunc k ≃+* RatFunc k)
    (hk : ∀ x, σ x ∈ V.1 ↔ x ∈ V.1) (x : RatFunc k) :
    1 < V.1.valuation (σ x) ↔ 1 < V.1.valuation x := by
  rw [← not_le, ← not_le, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, hk]

theorem gen (Q : ℕ) (σ : RatFunc k ≃+* RatFunc k)
    (hC : ∀ c, σ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (c ^ Q)) :
    (RatFunc.X : RatFunc k) ∈ IntermediateField.adjoin k ({σ RatFunc.X} : Set (RatFunc k)) := by
  let T : Subfield (RatFunc k) :=
    (IntermediateField.adjoin k ({σ RatFunc.X} : Set (RatFunc k))).toSubfield.comap σ.toRingHom
  have h := all_mem T (fun c => by
      show σ _ ∈ IntermediateField.adjoin k _
      rw [hC]; exact IntermediateField.algebraMap_mem _ _)
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) (σ.symm RatFunc.X)
  have : σ (σ.symm RatFunc.X) ∈ IntermediateField.adjoin k ({σ RatFunc.X} : Set (RatFunc k)) := h
  simpa using this



local notation "cc" => algebraMap k (RatFunc k)

theorem lin (p : k[X]) (hp : p.natDegree ≤ 1) :
    Polynomial.aeval (RatFunc.X : RatFunc k) p = cc (p.coeff 1) * RatFunc.X + cc (p.coeff 0) := by
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp [Polynomial.aeval_def]

theorem v_X_one (V : HPlace k (RatFunc k)) (h1 : OverPt (some 1) V) :
    V.1.valuation (RatFunc.X : RatFunc k) = 1 := by
  have h : V.1.valuation (RatFunc.X - cc 1) < 1 := h1
  have e : (RatFunc.X : RatFunc k) = (RatFunc.X - cc 1) + cc 1 := by ring
  have h' : V.1.valuation (RatFunc.X - cc 1) < V.1.valuation (cc 1) := h.trans_eq (by simp)
  rw [e, Valuation.map_add_eq_of_lt_right _ h']
  simp

theorem const_lt {V : HPlace k (RatFunc k)} {c : k} (h : V.1.valuation (cc c) < 1) : c = 0 := by
  by_contra hc
  rw [PointPlaceInjectivity.val_const V hc] at h
  exact lt_irrefl _ h

theorem main (Q : ℕ) (σ : RatFunc k ≃+* RatFunc k)
    (hC : ∀ c, σ (cc c) = cc (c ^ Q)) (V0 V1 Vi : HPlace k (RatFunc k))
    (h0 : OverPt (some 0) V0) (h1 : OverPt (some 1) V1) (hi : OverPt none Vi)
    (hk0 : ∀ x, σ x ∈ V0.1 ↔ x ∈ V0.1) (hk1 : ∀ x, σ x ∈ V1.1 ↔ x ∈ V1.1)
    (hki : ∀ x, σ x ∈ Vi.1 ↔ x ∈ Vi.1) : σ RatFunc.X = RatFunc.X := by
  set y := σ RatFunc.X with hy
  obtain ⟨p, q, hq, hp1, hq1, hrel⟩ := exists_mobius_of_adjoin_eq (k := k) RatFunc.transcendental_X
    (w := y) (by
      have := all_mem (IntermediateField.adjoin k ({RatFunc.X} : Set (RatFunc k))).toSubfield
        (fun c => IntermediateField.algebraMap_mem _ c)
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) y
      exact this) (gen Q σ hC)
  rw [lin p hp1, lin q hq1] at hrel
  have hX0 : V0.1.valuation (RatFunc.X : RatFunc k) < 1 := by
    have : V0.1.valuation (RatFunc.X - cc 0) < 1 := h0
    simpa using this
  have hy0 : V0.1.valuation y < 1 := (lt_iff V0 σ hk0 _).2 hX0
  have hle : ∀ (V : HPlace k (RatFunc k)) (c : k), V.1.valuation (cc c) ≤ 1 :=
    fun V c => (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have hp0 : p.coeff 0 = 0 := by
    apply const_lt (V := V0)
    have e : cc (p.coeff 0) = y * (cc (q.coeff 1) * RatFunc.X + cc (q.coeff 0)) - cc (p.coeff 1) * RatFunc.X := by
      rw [hrel]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      have hb : V0.1.valuation (cc (q.coeff 1) * RatFunc.X + cc (q.coeff 0)) ≤ 1 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hle V0 _))
        rw [map_mul]; exact mul_le_one' (hle V0 _) hX0.le
      exact lt_of_le_of_lt (mul_le_mul_right hb _) (by rwa [mul_one])
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_left (hle V0 _) _) (by rwa [one_mul])
  erw [hp0, map_zero (F := _ →+* _), add_zero] at hrel
  have hXi : 1 < Vi.1.valuation (RatFunc.X : RatFunc k) := hi
  have hyi : 1 < Vi.1.valuation y := (gt_iff Vi σ hki _).2 hXi
  have hXi0 : 0 < Vi.1.valuation (RatFunc.X : RatFunc k) := lt_trans zero_lt_one hXi
  have hq1z : q.coeff 1 = 0 := by
    by_contra hne
    have e1 : Vi.1.valuation (cc (q.coeff 1) * RatFunc.X) = Vi.1.valuation (RatFunc.X : RatFunc k) := by
      rw [map_mul, PointPlaceInjectivity.val_const Vi hne, one_mul]
    have e2 : Vi.1.valuation (cc (q.coeff 1) * RatFunc.X + cc (q.coeff 0)) =
        Vi.1.valuation (RatFunc.X : RatFunc k) := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [e1]; exact lt_of_le_of_lt (hle Vi _) hXi), e1]
    have e3 := congrArg Vi.1.valuation hrel
    rw [map_mul, e2, map_mul] at e3
    have h4 : 1 * Vi.1.valuation (RatFunc.X : RatFunc k) < Vi.1.valuation y * Vi.1.valuation RatFunc.X :=
      mul_lt_mul_of_pos_right hyi hXi0
    rw [e3, one_mul] at h4
    exact absurd (lt_of_lt_of_le h4 (le_trans (mul_le_mul_left (hle Vi _) _) (by rw [one_mul])))
      (lt_irrefl _)
  rw [hq1z, map_zero, zero_mul, zero_add] at hrel
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0'
    apply hq
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq1, hq1z, h0']
    simp
  have hcq : cc (q.coeff 0) ≠ 0 := by simpa using hq0
  have hy1 : V1.1.valuation (y - cc 1) < 1 := by
    have := (lt_iff V1 σ hk1 (RatFunc.X - cc 1)).2 h1
    rwa [map_sub, hC, one_pow] at this
  have hX1 : V1.1.valuation (RatFunc.X - cc 1) < 1 := h1
  have hpq : p.coeff 1 = q.coeff 0 := by
    rw [← sub_eq_zero]
    apply const_lt (V := V1)
    have e : cc (p.coeff 1 - q.coeff 0) * RatFunc.X = ((y - cc 1) - (RatFunc.X - cc 1)) * cc (q.coeff 0) := by
      rw [map_sub, sub_mul, ← hrel]; ring
    have e2 := congrArg V1.1.valuation e
    rw [map_mul, map_mul, v_X_one V1 h1, mul_one] at e2
    rw [e2, PointPlaceInjectivity.val_const V1 hq0, mul_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hy1 hX1)
  rw [hpq, mul_comm (cc (q.coeff 0))] at hrel
  exact mul_right_cancel₀ hcq hrel

end ThreePointRigidity
end HR
end G
end PadicSections
