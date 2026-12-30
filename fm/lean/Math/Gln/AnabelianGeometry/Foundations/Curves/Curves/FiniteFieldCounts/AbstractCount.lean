import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.PrimePowerCardinality

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion

private theorem norm_natCast_padicAlgCl₂ (l : ℕ) [Fact l.Prime] (n : ℕ) :
    ‖(n : PadicAlgCl l)‖ = ‖(n : ℚ_[l])‖ := by
  have h := PadicAlgCl.norm_extends (p := l) (n : ℚ_[l])
  simpa using h

private theorem norm_prod_geom_sum_eq_pow_card (l : ℕ) [Fact l.Prime] (hG : PadicGeomSumNormNearOne) (e : ℕ)
    (t : Multiset (PadicAlgCl l)) (ht : ∀ b ∈ t, ‖b ^ e - 1‖ < ‖(l : PadicAlgCl l)‖) :
    ‖(t.map fun b => ∑ i ∈ Finset.range l, (b ^ e) ^ i).prod‖ =
      ‖(l : PadicAlgCl l)‖ ^ Multiset.card t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
      ih (fun b hb => ht b (Multiset.mem_cons_of_mem hb)),
      hG l _ (ht a (Multiset.mem_cons_self a t)), Multiset.card_cons, pow_succ']

theorem abstractPrimeTorsionCount_of_classNumberFormula (hZ : AbstractClassNumberFormula) (hU : PadicUnitsCommonPowerNearOne) (hG : PadicGeomSumNormNearOne)
    (hK : AbstractNormSurjectiveKernel) : AbstractPrimeTorsionCount := by
  intro X τ P0 Pr Q g hA l hl hlQ hf1 hf2
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨s, hcard, hint, hprod, hh⟩ := hZ X τ P0 Pr Q g hA l
  obtain ⟨m0, hm0, hm0j⟩ := hU l Q g s hlQ hint hprod
  obtain ⟨m, hm, hdvd, c, hc, hKc⟩ := hK X τ P0 Pr Q g hA l hl hf1 hf2 m0 hm0
  obtain ⟨j, rfl⟩ := hdvd
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h] at hm
    · exact h
  obtain ⟨k, hk⟩ := card_prime_torsion_eq_pow (AbstractPicZero X Pr) l hl hf1
  have h1 := (hh (m0 * j) hm).2
  have h2 := (hh (m0 * j * l) (Nat.mul_pos hm hl.pos)).2
  have hsplit : (s.map fun b => 1 - b ^ (m0 * j * l)).prod =
      (s.map fun b => 1 - b ^ (m0 * j)).prod *
        (s.map fun b => ∑ i ∈ Finset.range l, (b ^ (m0 * j)) ^ i).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    rw [mul_neg_geom_sum, pow_mul]
  have hne : (Nat.card (InvariantDegreeZeroClasses (τ ^ (m0 * j)) Pr) : PadicAlgCl l) ≠ 0 := by
    have := (hh (m0 * j) hm).1
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have e1 : (Nat.card (InvariantDegreeZeroClasses (τ ^ (m0 * j)) Pr) : PadicAlgCl l) *
      (s.map fun b => ∑ i ∈ Finset.range l, (b ^ (m0 * j)) ^ i).prod =
      (Nat.card (InvariantDegreeZeroClasses (τ ^ (m0 * j * l)) Pr) : PadicAlgCl l) := by
    rw [h2, hsplit, h1]
  have key : (s.map fun b => ∑ i ∈ Finset.range l, (b ^ (m0 * j)) ^ i).prod =
      ((l ^ k : ℕ) : PadicAlgCl l) * (c : PadicAlgCl l) := by
    apply mul_left_cancel₀ hne
    rw [e1, hKc, hk]
    push_cast
    ring
  have hL := norm_prod_geom_sum_eq_pow_card l hG (m0 * j) s (fun b hb => hm0j j hj b hb)
  rw [key, hcard, norm_mul, norm_natCast_padicAlgCl₂ l c,
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr hc),
    mul_one, Nat.cast_pow, norm_pow] at hL
  have hnl : ‖(l : PadicAlgCl l)‖ = (l : ℝ)⁻¹ := by
    rw [norm_natCast_padicAlgCl₂, Padic.norm_p]
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  have hkg : k = 2 * g := by
    rw [hnl] at hL
    exact pow_right_injective₀ (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hl1).ne hL
  rw [hk, hkg]

end K
end PadicSections
