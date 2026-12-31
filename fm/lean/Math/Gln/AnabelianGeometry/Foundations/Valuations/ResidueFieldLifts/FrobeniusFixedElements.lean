import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.Layer
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

theorem not_isUnit_prime_of_charP (hc : CharP κ l) : ¬ IsUnit (l : b.O) := by
  intro h
  have hl : IsLocalHom b.r := b.ok.1.2.2
  have := h.map b.r
  rw [map_natCast, CharP.cast_eq_zero] at this
  exact not_isUnit_zero this

omit [Fact l.Prime] in
theorem pow_pow_mul_eq_self_of_pow_pow_eq₃ {R : Type} [Monoid R] {a : R} {n : ℕ} (h : a ^ l ^ n = a) :
    ∀ k, a ^ l ^ (n * k) = a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

def FrobeniusPeriodicSubring (hc : CharP κ l) : Subring b.O where
  carrier := {x | ∃ n, 0 < n ∧ (Ideal.Quotient.mk (Ideal.span {(l : b.O)}) x) ^ l ^ n =
    Ideal.Quotient.mk (Ideal.span {(l : b.O)}) x}
  zero_mem' := ⟨1, one_pos, by rw [map_zero, pow_one, zero_pow (Fact.out : l.Prime).ne_zero]⟩
  one_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    have : Nontrivial (b.O ⧸ Ideal.span {(l : b.O)}) := Ideal.Quotient.nontrivial_iff.2
      (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_isUnit_prime_of_charP b hc)
    have : CharP (b.O ⧸ Ideal.span {(l : b.O)}) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [map_add, add_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq₃ hx m, mul_comm, pow_pow_mul_eq_self_of_pow_pow_eq₃ hy n]
  mul_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [map_mul, mul_pow, pow_pow_mul_eq_self_of_pow_pow_eq₃ hx m, mul_comm n m, pow_pow_mul_eq_self_of_pow_pow_eq₃ hy n]
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    have : Nontrivial (b.O ⧸ Ideal.span {(l : b.O)}) := Ideal.Quotient.nontrivial_iff.2
      (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_isUnit_prime_of_charP b hc)
    have : CharP (b.O ⧸ Ideal.span {(l : b.O)}) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)
    have : ExpChar (b.O ⧸ Ideal.span {(l : b.O)}) l := ExpChar.prime Fact.out
    refine ⟨n, hn, ?_⟩
    have := map_neg (iterateFrobenius (b.O ⧸ Ideal.span {(l : b.O)}) l n)
      (Ideal.Quotient.mk _ x)
    rw [iterateFrobenius_def, iterateFrobenius_def, hx] at this
    rw [map_neg, this]

theorem mem_maximalIdeal_iff_residue_eq_zero {x : b.O} : x ∈ IsLocalRing.maximalIdeal b.O ↔ b.r x = 0 := by
  have hl : IsLocalHom b.r := b.ok.1.2.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h; by_contra h'; exact h ((isUnit_map_iff b.r x).1 (Ne.isUnit h'))
  · intro h hu; have := hu.map b.r; rw [h] at this; exact not_isUnit_zero this

theorem frobeniusPeriodicSubring_ker (hc : CharP κ l) {w : b.O} (hw : w ∈ FrobeniusPeriodicSubring b hc) (h0 : b.r w = 0) :
    w ∈ Ideal.span {(l : b.O)} := by
  obtain ⟨n, hn, h⟩ := hw
  have hwu : w ∈ IsLocalRing.maximalIdeal b.O := (mem_maximalIdeal_iff_residue_eq_zero b).2 h0
  have h1 : w ^ l ^ n - w ∈ Ideal.span {(l : b.O)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h, sub_self]
  have hk : 2 ≤ l ^ n := le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow hn.ne' l)
  have hu : IsUnit (1 - w ^ (l ^ n - 1)) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    ((IsLocalRing.mem_maximalIdeal _).1 (Ideal.pow_mem_of_mem _ hwu _ (by omega)))
  have heq : w * (1 - w ^ (l ^ n - 1)) = -(w ^ l ^ n - w) := by
    have : w ^ l ^ n = w * w ^ (l ^ n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [this]; ring
  obtain ⟨u, hu'⟩ := hu
  have : w = -(w ^ l ^ n - w) * ↑u⁻¹ := by
    calc w = w * ↑u * ↑u⁻¹ := by simp
      _ = -(w ^ l ^ n - w) * ↑u⁻¹ := by rw [hu', heq]
  rw [this]
  exact Ideal.mul_mem_right _ _ (neg_mem h1)

theorem mem_integers_of_pow_eq_self {a : Ω} {q : ℕ} (hq : 2 ≤ q) (h : a ^ q = a) : a ∈ b.O := by
  by_cases ha : a = 0
  · rw [ha]; exact b.O.zero_mem
  rw [← ValuationSubring.valuation_le_one_iff]
  have h0 : b.O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have h1 : b.O.valuation a ^ (q - 1) = 1 ^ (q - 1) := by
    have := congrArg b.O.valuation h
    rw [map_pow] at this
    rw [one_pow]
    apply mul_left_cancel₀ h0
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), this]
  rw [LtL_powinj (by omega) h1]

theorem frobeniusPeriodicSubring_surj (hc : CharP κ l) (hF : PadicSections.V.IsAlgebraicOverFiniteField κ) (c : κ) :
    ∃ w ∈ FrobeniusPeriodicSubring b hc, b.r w = c := by
  have := hc
  have hA := LtL_algClosed b
  obtain ⟨n, hn, hcn⟩ := PadicSections.G.LayerFrobenius.exists_pow_prime_pow_eq_self₂ l hF c
  obtain ⟨x, hx⟩ := b.ok.2.1 c
  set q := l ^ n with hq
  have hq2 : 2 ≤ q := le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow (by omega) l)
  set f : Polynomial Ω := X ^ q - X with hf
  have hfm : f.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < q))
  have hsplit : (f.roots.map fun a => X - C a).prod = f :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfm (IsAlgClosed.card_roots_eq_natDegree)
  have hroot : ∀ a ∈ f.roots, a ^ q = a := by
    intro a ha
    have := (mem_roots hfm.ne_zero).1 ha
    simpa [hf, IsRoot, sub_eq_zero] using this
  have hex : ∃ a ∈ f.roots, b.O.valuation ((x : Ω) - a) < 1 := by
    by_contra hne
    push Not at hne
    have hall : ∀ v ∈ f.roots.map (fun a => b.O.valuation ((x : Ω) - a)), v = 1 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hv
      refine le_antisymm ?_ (hne a ha)
      rw [ValuationSubring.valuation_le_one_iff]
      exact b.O.sub_mem x.2 (mem_integers_of_pow_eq_self b hq2 (hroot a ha))
    have hev : f.eval (x : Ω) = (f.roots.map fun a => (x : Ω) - a).prod := by
      conv_lhs => rw [← hsplit]
      rw [eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl (fun a _ => ?_)
      simp
    have hv1 : b.O.valuation (f.eval (x : Ω)) = 1 := by
      rw [hev, map_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_one (fun v hv => hall v (by simpa using hv))
    have hm : x ^ q - x ∈ IsLocalRing.maximalIdeal b.O := by
      rw [mem_maximalIdeal_iff_residue_eq_zero, map_sub, map_pow, hx, hcn, sub_self]
    rw [ValuationSubring.valuation_lt_one_iff] at hm
    have : f.eval (x : Ω) = ((x ^ q - x : b.O) : Ω) := by simp [hf]
    rw [this] at hv1
    exact absurd hv1 (ne_of_lt hm)
  obtain ⟨a, ha, hlt⟩ := hex
  have haO : a ∈ b.O := mem_integers_of_pow_eq_self b hq2 (hroot a ha)
  refine ⟨⟨a, haO⟩, ⟨n, by omega, ?_⟩, ?_⟩
  · rw [← map_pow]; congr 1; exact Subtype.ext (by simpa using hroot a ha)
  · have hm : x - ⟨a, haO⟩ ∈ IsLocalRing.maximalIdeal b.O := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hlt
    rw [mem_maximalIdeal_iff_residue_eq_zero, map_sub, sub_eq_zero] at hm
    rw [← hm, hx]

end
end PadicSections.G.LocalCurveModels
