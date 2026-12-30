import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField

noncomputable section

namespace PadicSections
namespace G
namespace OmExR

open Polynomial

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem fin_pow (k : Type) [Field k] [Finite k] [CharP k p] (x : AlgebraicClosure k) :
    ∃ n, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional k (IntermediateField.adjoin k {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have : Finite (IntermediateField.adjoin k {x}) := Module.finite_of_finite k
  let : Fintype (IntermediateField.adjoin k {x}) := Fintype.ofFinite _
  have : CharP (IntermediateField.adjoin k {x}) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card (IntermediateField.adjoin k {x}) p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card
    (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ : IntermediateField.adjoin k {x})
  rw [hn] at h
  exact congrArg Subtype.val h

theorem good (n : ℕ) (hn : 1 ≤ n) : (((p ^ n - 1 : ℕ) : ℕ) : TeichmullerResidueField p) ≠ 0 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_pow, p_zero,
    zero_pow (by omega), zero_sub, neg_ne_zero]
  exact one_ne_zero

def emb (k : Type) [Field k] [Finite k] [CharP k p] : AlgebraicClosure k →+* TeichmullerResidueField p := by
  haveI : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  letI : Algebra (ZMod p) (AlgebraicClosure k) := ZMod.algebra _ p
  letI : Algebra (ZMod p) (TeichmullerResidueField p) := ZMod.algebra _ p
  haveI : IsAlgClosed (TeichmullerResidueField p) := isAlgClosed p
  haveI : Algebra.IsAlgebraic (ZMod p) (AlgebraicClosure k) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨n, hn, hx⟩ := fin_pow p k x
    refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega)
      (Fact.out : p.Prime).one_lt, ?_⟩
    simp [hx]
  exact (IsAlgClosed.lift : AlgebraicClosure k →ₐ[ZMod p] TeichmullerResidueField p).toRingHom

end OmExR
end G
end PadicSections

namespace PadicSections
namespace G
namespace OmExR

variable (p : ℕ) [Fact p.Prime]

local notation "res" => IsLocalRing.residue (OO p)

theorem eq_of_pow_eq_one_of_residue_eq {N : ℕ} (hN : (N : TeichmullerResidueField p) ≠ 0) {a b : OO p} (ha : a ^ N = 1) (hb : b ^ N = 1)
    (h : res a = res b) : a = b := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hN Nat.cast_zero
  by_contra hne
  set η := b * a ^ (N - 1) with hη
  have haa : a ^ (N - 1) * a = 1 := by rw [pow_sub_one_mul hN0, ha]
  have hηN : η ^ N = 1 := by
    rw [hη, mul_pow, ← pow_mul, mul_comm (N - 1) N, pow_mul, ha, one_pow, hb, one_mul]
  have hη1 : η ≠ 1 := by
    intro h1
    apply hne
    calc a = a * (b * a ^ (N - 1)) := by rw [← hη, h1, mul_one]
      _ = b * (a ^ (N - 1) * a) := by ring
      _ = b := by rw [haa, mul_one]
  have hs : (∑ i ∈ Finset.range N, η ^ i) = 0 := by
    have := geom_sum_mul η N
    rw [hηN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hη1)
  have hr : res η = 1 := by
    rw [hη, map_mul, map_pow, ← h, ← map_pow, ← map_mul, mul_comm, haa, map_one]
  have := congrArg res hs
  rw [map_sum, map_zero] at this
  simp only [map_pow, hr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at this
  exact hN this

theorem existsO {N : ℕ} (hN : (N : TeichmullerResidueField p) ≠ 0) (y : TeichmullerResidueField p) (hy : y ^ N = 1) :
    ∃ a : OO p, a ^ N = 1 ∧ res a = y := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hN Nat.cast_zero
  have : NeZero N := ⟨hN0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N
  have hnorm : ‖ζ‖ ≤ 1 := by
    have h1 : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).1 h1]
  set ζO : OO p := ⟨ζ, (mem_padicIntegers_iff_norm_le_one₇ p ζ).2 hnorm⟩
  have hζO : IsPrimitiveRoot ζO N :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (OO p) (PadicAlgCl p)) hζ
      (FaithfulSMul.algebraMap_injective _ _)
  have hr : IsPrimitiveRoot (res ζO) N := by
    refine IsPrimitiveRoot.mk_of_lt _ (Nat.pos_of_ne_zero hN0)
      (by rw [← map_pow, hζO.pow_eq_one, map_one]) fun l hl0 hlN hl => ?_
    apply hζO.pow_ne_one_of_pos_of_lt hl0.ne' hlN
    refine eq_of_pow_eq_one_of_residue_eq p hN (by rw [← pow_mul, mul_comm, pow_mul, hζO.pow_eq_one, one_pow]) (one_pow N) ?_
    rw [map_pow, hl, map_one]
  obtain ⟨i, -, hi⟩ := hr.eq_pow_of_pow_eq_one hy
  exact ⟨ζO ^ i, by rw [← pow_mul, mul_comm, pow_mul, hζO.pow_eq_one, one_pow],
    by rw [map_pow, hi]⟩

end OmExR
end G
end PadicSections
