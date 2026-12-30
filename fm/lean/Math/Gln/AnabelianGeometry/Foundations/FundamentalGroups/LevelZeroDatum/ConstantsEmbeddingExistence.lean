import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace AlgebraicOfFrobeniusPower

open Polynomial

theorem isAlg_of_pow {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (x : F) (n : ℕ) (hn : 1 ≤ n) (hx : x ^ (p ^ n) = x) : IsAlgebraic (ZMod p) x := by
  refine ⟨X ^ (p ^ n) - X, ?_, ?_⟩
  · exact FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (by omega) (Fact.out : p.Prime).one_lt
  · simp [hx]

end AlgebraicOfFrobeniusPower

theorem exists_constantsEmbedding {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)
    (hp : (p : D.Om) = 0) : ∃ e1, HE.IsConstantFieldEmbedding p D e1 := by
  have : CharP D.Om p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  letI : Algebra (ZMod p) D.Om := ZMod.algebra D.Om p
  let E := algebraicClosure (ZMod p) D.Om
  let f : E →ₐ[ZMod p] HE.RatFuncZModClosure p := IsAlgClosed.lift
  classical
  let e1 : D.Om → HE.RatFuncZModClosure p := fun x => if h : x ∈ E then f ⟨x, h⟩ else 0
  have he : ∀ x (h : x ∈ E), e1 x = f ⟨x, h⟩ := fun x h => dif_pos h
  have hmem : ∀ x ∈ HE.algebraicConstants p D, x ∈ E := by
    rintro x ⟨n, hn, hx⟩
    exact mem_algebraicClosure_iff.2 (AlgebraicOfFrobeniusPower.isAlg_of_pow x n hn hx)
  refine ⟨e1, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [he x (hmem x hx), he y (hmem y hy)] at hxy
    have := f.toRingHom.injective hxy
    simpa using congrArg Subtype.val this
  · rintro x hx
    obtain ⟨n, hn, hxn⟩ := hx
    refine ⟨n, hn, ?_⟩
    rw [he x (hmem x ⟨n, hn, hxn⟩), ← map_pow]
    congr 1
    exact Subtype.ext (by simpa using hxn)
  · rw [he 1 E.one_mem]
    exact map_one f
  · intro x hx y hy
    have hx' := hmem x hx
    have hy' := hmem y hy
    refine ⟨?_, ?_⟩
    · rw [he _ (E.add_mem hx' hy'), he x hx', he y hy', ← map_add]
      rfl
    · rw [he _ (E.mul_mem hx' hy'), he x hx', he y hy', ← map_mul]
      rfl

end G
end PadicSections

end
