import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.InertiaValues
import Mathlib.FieldTheory.Finite.Trace
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear.TraceDualBasis₂
open Finset
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb]
theorem rmul {M : Type} [AddCommMonoid M] (g : ℕ → M) (f n : ℕ) : ∑ i ∈ range (f * n), g i = ∑ i ∈ range n, ∑ k ∈ range f, g (f * i + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
theorem sum_pow_natCard [Finite ka] {ι : Type} (s : Finset ι) (g : ι → kb) : (∑ i ∈ s, g i) ^ Nat.card ka = ∑ i ∈ s, g i ^ Nat.card ka := by
  have := Fintype.ofFinite ka
  rw [Nat.card_eq_fintype_card]
  exact map_sum (FiniteField.frobeniusAlgHom ka kb) g s
theorem shift {y : kb} {q n : ℕ} (h : y ^ q ^ n = y) : ∑ i ∈ range n, (y ^ q) ^ q ^ i = ∑ i ∈ range n, y ^ q ^ i := by
  have a := sum_range_succ (fun i => y ^ q ^ i) n
  rw [sum_range_succ', h, pow_zero, pow_one] at a
  rw [← add_right_cancel a]
  exact sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ']
theorem exists_algebraMap_eq_frobenius_trace [Finite ka] {y : kb} {n : ℕ} (h : y ^ Nat.card ka ^ n = y) : ∃ c : ka, algebraMap ka kb c = ∑ i ∈ range n, y ^ Nat.card ka ^ i :=
  InertiaValues.root (by rw [sum_pow_natCard, ← shift h]; exact sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm])
theorem algebraMap_pow_card_pow_eq_self₂ [Finite ka] (c : ka) (n : ℕ) : algebraMap ka kb c ^ Nat.card ka ^ n = algebraMap ka kb c := by
  have := Fintype.ofFinite ka
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
theorem dual [Finite ka] (p : ℕ) [Fact p.Prime] [CharP ka p] : ∃ (f : ℕ) (e d : Fin f → ka), Nat.card ka = p ^ f ∧
    ∀ (n : ℕ) (y : kb), y ^ Nat.card ka ^ n = y → ∑ i ∈ range n, y ^ Nat.card ka ^ i =
      ∑ j, algebraMap ka kb (e j) * ∑ i ∈ range (f * n), (algebraMap ka kb (d j) * y) ^ p ^ i := by
  let _ := ZMod.algebra ka p
  let b := Module.finBasis (ZMod p) ka
  have hq : Nat.card ka = p ^ Module.finrank (ZMod p) ka := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have : CharP kb p := charP_of_injective_algebraMap (algebraMap ka kb).injective p
  refine ⟨_, b.traceDual, b, hq, fun n y hy => ?_⟩
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_frobenius_trace hy
  rw [← hc, ← b.traceDual.sum_repr c, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm, map_mul, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod,
    map_sum, rmul, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [map_pow, map_mul, hc, sum_mul, sum_pow_char_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul, pow_mul, ← hq, mul_pow _ y, algebraMap_pow_card_pow_eq_self₂, mul_comm]
end PadicSections.G.PurityGeneralLinear.TraceDualBasis₂
