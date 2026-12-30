import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.GeometricSubgroupClosed
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem valuation_eq_one_of_pow_eq_one₉ (s : ValuationSubring (Cl K)) {y : Cl K} {N : ℕ} (hN : N ≠ 0)
    (hy : y ^ N = 1) : s.valuation y = 1 := by
  have hv : s.valuation y ^ N = 1 := by rw [← map_pow, hy, map_one]
  rcases lt_trichotomy (s.valuation y) 1 with h | h | h
  · exact absurd hv (ne_of_lt (pow_lt_one₀ zero_le h hN))
  · exact h
  · exact absurd hv (ne_of_gt (one_lt_pow₀ h hN))

theorem frobenius_valuation_eq_one_of_pow_prime_pow_eq_self (p : ℕ) (hp : p.Prime) (s : ValuationSubring (Cl K)) {y : Cl K} {n : ℕ}
    (hn : 1 ≤ n) (hy : y ^ (p ^ n) = y) (hy0 : y ≠ 0) : s.valuation y = 1 := by
  have h2 : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  apply valuation_eq_one_of_pow_eq_one₉ s (N := p ^ n - 1) (by omega)
  have : y * y ^ (p ^ n - 1) = y * 1 := by
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), hy]
  exact mul_left_cancel₀ hy0 this

theorem inertia_fixes_constants (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] {g : GK K}
    {s : ValuationSubring (Cl K)} (hg : InertAt g s) : ∀ x ∈ kSet (K := K) p, g x = x := by
  have : Fact p.Prime := ⟨hp⟩
  rintro x ⟨n, hn, hx⟩
  have hxs : x ∈ s := by
    rw [← s.valuation_le_one_iff]
    by_cases h0 : x = 0
    · rw [h0, map_zero]; exact zero_le
    · exact le_of_eq (frobenius_valuation_eq_one_of_pow_prime_pow_eq_self p hp s hn hx h0)
  by_contra hne
  have hd : g x - x ≠ 0 := sub_ne_zero.2 hne
  have hgx : (g x) ^ (p ^ n) = g x := by rw [← map_pow, hx]
  have hdp : (g x - x) ^ (p ^ n) = g x - x := by rw [sub_pow_char_pow, hgx, hx]
  have := frobenius_valuation_eq_one_of_pow_prime_pow_eq_self p hp s hn hdp hd
  exact absurd (hg.2 x hxs) (by rw [this]; exact lt_irrefl 1)

theorem pow_apply_eq_self_of_apply_eq_self₂ {g : GK K} {x : Cl K} (hx : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hx, ih]

theorem inertial_pow_factorial_mem_level (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP (Cl K) p]
    (D : Datum K) (hO : OmAx l D) {ta : GK K} {s : ValuationSubring (Cl K)} (hta : InertAt ta s)
    (m'' b : ℕ) (hb : 1 ≤ b) : ta ^ (Module.finrank K (D.Km m'')).factorial ∈ GLa l D m'' b := by
  obtain ⟨hfd, hgal⟩ := hO.2.2.2.2.2.2.2.1 m''
  rw [mem_levelGroup_iff_mem_fixingSubgroup, mem_fixingSubgroup_iff]
  rintro x (hx | hx)
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (pow_factorial_finrank_mem_fixingSubgroup (D.Km m'') ta) x hx
  · have hxk : x ∈ kSet (K := K) p :=
      ⟨_, (pow_pow_totient_prime_pow_eq_self p l b hp hl hpl hb x hx).1, (pow_pow_totient_prime_pow_eq_self p l b hp hl hpl hb x hx).2⟩
    exact pow_apply_eq_self_of_apply_eq_self₂ (inertia_fixes_constants p hp hta x hxk) _

theorem pow_mem_geometric_subgroup_level (p l : ℕ) (D : Datum K) (hO : OmAx l D) {y : GK K} {m' : ℕ}
    (hy : y ∈ barPart (K := K) p (D.Km m').fixingSubgroup) (m'' : ℕ) :
    y ^ (Module.finrank K (D.Km m'')).factorial ∈ barPart (K := K) p (D.Km m'').fixingSubgroup := by
  obtain ⟨hfd, hgal⟩ := hO.2.2.2.2.2.2.2.1 m''
  exact ⟨pow_factorial_finrank_mem_fixingSubgroup (D.Km m'') y, fun x hx => pow_apply_eq_self_of_apply_eq_self₂ (hy.2 x hx) _⟩

end G
end PadicSections

end
