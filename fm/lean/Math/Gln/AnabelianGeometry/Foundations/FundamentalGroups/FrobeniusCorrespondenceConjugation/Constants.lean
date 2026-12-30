import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsValuationRigidity

open HE

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [CharP F p]

def cs (p : ℕ) (F : Type) [Field F] : Set F := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

theorem cs_iter {x : F} {n : ℕ} (h : x ^ (p ^ n) = x) (k : ℕ) : x ^ (p ^ (n * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem cs_common {x y : F} (hx : x ∈ cs p F) (hy : y ∈ cs p F) :
    ∃ N : ℕ, 1 ≤ N ∧ x ^ (p ^ N) = x ∧ y ^ (p ^ N) = y := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), cs_iter hxn m, ?_⟩
  rw [Nat.mul_comm]; exact cs_iter hym n

theorem cs_sub {x y : F} (hx : x ∈ cs p F) (hy : y ∈ cs p F) : x - y ∈ cs p F := by
  obtain ⟨N, hN, h1, h2⟩ := cs_common hx hy
  exact ⟨N, hN, by rw [sub_pow_char_pow, h1, h2]⟩

theorem cs_add {x y : F} (hx : x ∈ cs p F) (hy : y ∈ cs p F) : x + y ∈ cs p F := by
  obtain ⟨N, hN, h1, h2⟩ := cs_common hx hy
  exact ⟨N, hN, by rw [add_pow_char_pow, h1, h2]⟩

theorem cs_mul {x y : F} (hx : x ∈ cs p F) (hy : y ∈ cs p F) : x * y ∈ cs p F := by
  obtain ⟨N, hN, h1, h2⟩ := cs_common hx hy
  exact ⟨N, hN, by rw [mul_pow, h1, h2]⟩

theorem cs_pow {x : F} (hx : x ∈ cs p F) (k : ℕ) : x ^ k ∈ cs p F := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← pow_mul, Nat.mul_comm, pow_mul, h]⟩

theorem cs_zero : (0 : F) ∈ cs p F :=
  ⟨1, le_rfl, by simp [hp.out.pos.ne']⟩

theorem cs_one : (1 : F) ∈ cs p F := ⟨1, le_rfl, by simp⟩

theorem cs_val_one (V : ValuationSubring F) {c : F} (hc : c ∈ cs p F) (h0 : c ≠ 0) :
    V.valuation c = 1 := by
  obtain ⟨n, hn, h⟩ := hc
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.out.one_lt
  have h1 : c ^ (p ^ n - 1) = 1 := by
    have : c ^ (p ^ n - 1) * c = 1 * c := by
      rw [← pow_succ, Nat.sub_add_cancel hpn.le, h, one_mul]
    exact mul_right_cancel₀ h0 this
  have h2 : V.valuation c ^ (p ^ n - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact (pow_eq_one_iff.mp h2).resolve_right (by omega)

theorem cs_mem (V : ValuationSubring F) {c : F} (hc : c ∈ cs p F) : c ∈ V := by
  by_cases h0 : c = 0
  · rw [h0]; exact V.zero_mem
  · exact (V.valuation_le_one_iff c).mp (le_of_eq (cs_val_one V hc h0))

theorem cs_eq_of_val (V : ValuationSubring F) {c c' : F} (hc : c ∈ cs p F) (hc' : c' ∈ cs p F)
    (hv : V.valuation (c - c') < 1) : c = c' := by
  by_contra hne
  have h0 : c - c' ≠ 0 := sub_ne_zero.mpr hne
  rw [cs_val_one V (cs_sub hc hc') h0] at hv
  exact lt_irrefl _ hv

theorem fr_const {E : Type} [Field E] [CharP (Cl E) p] {g : GK E} {u : ValuationSubring (Cl E)}
    {n : ℕ} (h : Fr p g u n) {c : Cl E} (hc : c ∈ kSet (K := E) p) : g c = c ^ (p ^ n) := by
  have hc' : c ∈ cs p (Cl E) := hc
  have hgc : g c ∈ cs p (Cl E) := by
    obtain ⟨m, hm, hcm⟩ := hc
    exact ⟨m, hm, by rw [← map_pow, hcm]⟩
  exact cs_eq_of_val u hgc (cs_pow hc' _) (h.2.2 c (cs_mem u hc'))

theorem cs_map {E : Type} [Field E] (g : GK E) {c : Cl E} (hc : c ∈ kSet (K := E) p) :
    g c ∈ kSet (K := E) p := by
  obtain ⟨m, hm, hcm⟩ := hc
  exact ⟨m, hm, by rw [← map_pow, hcm]⟩

end ConstantsValuationRigidity
end G
end PadicSections

end
