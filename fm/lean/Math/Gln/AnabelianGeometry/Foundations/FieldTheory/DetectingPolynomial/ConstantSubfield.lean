import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

namespace PadicSections
namespace G

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) [CharP D.Om p]

theorem pow_char_pow_mul_eq_self {x : D.Om} {n : ℕ} (hx : x ^ (p ^ n) = x) (j : ℕ) :
    x ^ (p ^ (n * j)) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem exists_common_frobenius_period {x y : D.Om} (hx : x ∈ HE.algebraicConstants p D) (hy : y ∈ HE.algebraicConstants p D) :
    ∃ N, 1 ≤ N ∧ x ^ (p ^ N) = x ∧ y ^ (p ^ N) = y := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨k, hk, hyk⟩ := hy
  refine ⟨n * k, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
    pow_char_pow_mul_eq_self D hxn k, ?_⟩
  rw [Nat.mul_comm]
  exact pow_char_pow_mul_eq_self D hyk n

theorem add_mem_algebraicConstants {x y : D.Om} (hx : x ∈ HE.algebraicConstants p D) (hy : y ∈ HE.algebraicConstants p D) :
    x + y ∈ HE.algebraicConstants p D := by
  obtain ⟨N, hN, h1, h2⟩ := exists_common_frobenius_period D hx hy
  exact ⟨N, hN, by rw [add_pow_char_pow, h1, h2]⟩

theorem mul_mem_algebraicConstants {x y : D.Om} (hx : x ∈ HE.algebraicConstants p D) (hy : y ∈ HE.algebraicConstants p D) :
    x * y ∈ HE.algebraicConstants p D := by
  obtain ⟨N, hN, h1, h2⟩ := exists_common_frobenius_period D hx hy
  exact ⟨N, hN, by rw [mul_pow, h1, h2]⟩

theorem neg_mem_algebraicConstants {x : D.Om} (hx : x ∈ HE.algebraicConstants p D) : -x ∈ HE.algebraicConstants p D := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [neg_eq_zero_sub, sub_pow_char_pow, h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩

theorem inv_mem_algebraicConstants {x : D.Om} (hx : x ∈ HE.algebraicConstants p D) : x⁻¹ ∈ HE.algebraicConstants p D := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [inv_pow, h]⟩

theorem one_mem_constants : (1 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp⟩

theorem zero_mem_algebraicConstants : (0 : D.Om) ∈ HE.algebraicConstants p D :=
  ⟨1, le_rfl, by rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩

variable (l : ℕ)

def levelConstantField (m b : ℕ) : Subfield D.Om where
  carrier := HE.LevelConstants p l D m b
  mul_mem' := fun hx hy => ⟨(HE.LevelCompositumField l D m b).mul_mem hx.1 hy.1, mul_mem_algebraicConstants D hx.2 hy.2⟩
  one_mem' := ⟨(HE.LevelCompositumField l D m b).one_mem, one_mem_constants D⟩
  add_mem' := fun hx hy => ⟨(HE.LevelCompositumField l D m b).add_mem hx.1 hy.1, add_mem_algebraicConstants D hx.2 hy.2⟩
  zero_mem' := ⟨(HE.LevelCompositumField l D m b).zero_mem, zero_mem_algebraicConstants D⟩
  neg_mem' := fun hx => ⟨(HE.LevelCompositumField l D m b).neg_mem hx.1, neg_mem_algebraicConstants D hx.2⟩
  inv_mem' := fun x hx => ⟨(HE.LevelCompositumField l D m b).inv_mem hx.1, inv_mem_algebraicConstants D hx.2⟩

theorem constantsEmbedding_zero (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) : e1 0 = 0 := by
  have h := (he1.2.2.2 0 (zero_mem_algebraicConstants D) 0 (zero_mem_algebraicConstants D)).1
  rw [add_zero] at h
  exact (left_eq_add.1 h)

def levelConstantEmbedding (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (m b : ℕ) :
    levelConstantField D l m b →+* HE.RatFuncZModClosure p where
  toFun x := e1 x
  map_one' := he1.2.2.1
  map_mul' x y := (he1.2.2.2 x x.2.2 y y.2.2).2
  map_zero' := constantsEmbedding_zero D e1 he1
  map_add' x y := (he1.2.2.2 x x.2.2 y y.2.2).1

theorem levelConstantEmbedding_apply (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (m b : ℕ)
    (x : levelConstantField D l m b) : levelConstantEmbedding D l e1 he1 m b x = e1 x := rfl

theorem levelConstantEmbedding_inj (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (m b : ℕ) :
    Function.Injective (levelConstantEmbedding D l e1 he1 m b) := fun x y h =>
  Subtype.ext (he1.1 x.2.2 y.2.2 h)

theorem levelConstantEmbedding_k (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (m b : ℕ)
    (x : levelConstantField D l m b) :
    levelConstantEmbedding D l e1 he1 m b x ∈ HE.kSet (K := RatFunc (ZMod p)) p := he1.2.1 x.2.2

end G
end PadicSections
