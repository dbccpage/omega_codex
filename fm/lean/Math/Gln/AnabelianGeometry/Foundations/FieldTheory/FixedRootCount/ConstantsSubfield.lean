import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.ConstantsAlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

def algebraicConstantsSubfield (p : ℕ) [Fact p.Prime] (D : HE.Datum K) [CharP D.Om p] : Subfield D.Om where
  carrier := HE.algebraicConstants p D
  mul_mem' ha hb := (rc1KRing_holds p D.Om _ _ ha hb).2.1
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' ha hb := (rc1KRing_holds p D.Om _ _ ha hb).1
  zero_mem' := ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  neg_mem' ha := (rc1KRing_holds p D.Om _ _ ha ha).2.2
  inv_mem' a ha := by
    obtain ⟨k, hk, h⟩ := ha
    exact ⟨k, hk, by rw [inv_pow, h]⟩

theorem constantsMap_zero (p : ℕ) [Fact p.Prime] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p)
    (he1 : HE.IsConstantFieldEmbedding p D e1) : e1 0 = 0 := by
  have h0 : (0 : D.Om) ∈ HE.algebraicConstants p D :=
    ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  have := (he1.2.2.2 0 h0 0 h0).1
  simp only [add_zero] at this
  exact left_eq_add.1 this

def constantsRingHom (p : ℕ) [Fact p.Prime] (D : HE.Datum K) [CharP D.Om p] (e1 : D.Om → HE.RatFuncZModClosure p)
    (he1 : HE.IsConstantFieldEmbedding p D e1) : algebraicConstantsSubfield p D →+* HE.RatFuncZModClosure p where
  toFun z := e1 z
  map_one' := he1.2.2.1
  map_mul' x y := (he1.2.2.2 x x.2 y y.2).2
  map_zero' := constantsMap_zero p D e1 he1
  map_add' x y := (he1.2.2.2 x x.2 y y.2).1

theorem X_not_constant (p : ℕ) [Fact p.Prime] : ¬ ∃ M, 1 ≤ M ∧ (HE.cX p) ^ (p ^ M) = HE.cX p := by
  rintro ⟨M, hM, h⟩
  have h1 : (RatFunc.X : RatFunc (ZMod p)) ^ (p ^ M) = RatFunc.X :=
    (algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)).injective (by rw [map_pow]; exact h)
  rw [← RatFunc.algebraMap_X, ← map_pow] at h1
  have h2 := RatFunc.algebraMap_injective (ZMod p) h1
  have h3 := congrArg natDegree h2
  rw [natDegree_X_pow, natDegree_X] at h3
  have : 2 ≤ p ^ M := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ M := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hM
  omega

theorem eval2RingHom_constantsSubfield_injective (p : ℕ) [Fact p.Prime] (D : HE.Datum K) [CharP D.Om p] (t : D.Om)
    (ht : t ∉ HE.algebraicConstants p D) : Function.Injective (eval₂RingHom (algebraicConstantsSubfield p D).subtype t) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  by_contra h0
  have hne : h.map (algebraicConstantsSubfield p D).subtype ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraicConstantsSubfield p D).subtype.injective).2 h0
  have hev : (h.map (algebraicConstantsSubfield p D).subtype).eval t = 0 := by rw [eval_map]; exact hh
  exact ht (rc1Closed_holds p D.Om _ hne (fun i => by rw [coeff_map]; exact (h.coeff i).2) t hev)

theorem eval2RingHom_constantsRingHom_injective (p : ℕ) [Fact p.Prime] (D : HE.Datum K) [CharP D.Om p]
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) :
    Function.Injective (eval₂RingHom (constantsRingHom p D e1 he1) (HE.cX p)) := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have : CharP (HE.RatFuncZModClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)).injective p
  rw [injective_iff_map_eq_zero]
  intro h hh
  by_contra h0
  have hne : h.map (constantsRingHom p D e1 he1) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (constantsRingHom p D e1 he1).injective).2 h0
  have hev : (h.map (constantsRingHom p D e1 he1)).eval (HE.cX p) = 0 := by rw [eval_map]; exact hh
  exact X_not_constant p (rc1Closed_holds p (HE.RatFuncZModClosure p) _ hne
    (fun i => by rw [coeff_map]; exact he1.2.1 (h.coeff i).2) _ hev)

end G
end PadicSections

end
