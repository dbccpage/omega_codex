import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.PadicUnits.PowerCongruentToOne

namespace PadicSections
namespace Z

private theorem norm_pow_sub_one_le_ultrametric {K : Type} [NormedField K] [IsUltrametricDist K] (y : K)
    (hy : ‖y‖ ≤ 1) (k : ℕ) : ‖y ^ k - 1‖ ≤ ‖y - 1‖ := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [show y ^ (i + 1) - 1 = y * (y ^ i - 1) + (y - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ih

private theorem norm_multiset_prod_le_one_of_norm_le_one {K : Type} [NormedField K] (t : Multiset K)
    (ht : ∀ b ∈ t, ‖b‖ ≤ 1) : ‖t.prod‖ ≤ 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := ht a (Multiset.mem_cons_self a t)
    have h2 := ih fun b hb => ht b (Multiset.mem_cons_of_mem hb)
    calc ‖a‖ * ‖t.prod‖ ≤ 1 * 1 := mul_le_mul ha h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem norm_eq_one_of_norm_prod_eq_one {K : Type} [NormedField K] (s : Multiset K)
    (hs : ∀ b ∈ s, ‖b‖ ≤ 1) (hp : ‖s.prod‖ = 1) : ∀ b ∈ s, ‖b‖ = 1 := by
  intro b hb
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.prod_cons, norm_mul] at hp
  have h2 := norm_multiset_prod_le_one_of_norm_le_one t fun c hc => hs c (Multiset.mem_cons_of_mem hc)
  have h1 := hs b hb
  have : 1 ≤ ‖b‖ := by
    calc (1 : ℝ) = ‖b‖ * ‖t.prod‖ := hp.symm
      _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖b‖ := mul_one _
  exact le_antisymm h1 this

private theorem exists_norm_pow_sub_one_lt_of_isIntegral (l : ℕ) [Fact l.Prime] (b : PadicAlgCl l) (hb : IsIntegral ℤ b)
    (hb1 : ‖b‖ = 1) : ∃ n : ℕ, 1 ≤ n ∧ ‖b ^ n - 1‖ < ‖(l : PadicAlgCl l)‖ := by
  have hl := AbsoluteGrothendieck.ClassGroupPTorsion.norm_natCast_padicAlgCl l
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨n, hn, h⟩ := exists_norm_pow_sub_one_le_of_isIntegral₂ b hb hb1 (l ^ 2) (Nat.one_le_pow _ _ (Fact.out : l.Prime).pos)
  refine ⟨n, hn, h.trans_lt ?_⟩
  rw [Nat.cast_pow, norm_pow, hl]
  have h0 : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have h1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  nlinarith

private theorem exists_norm_pow_mul_sub_one_lt (l : ℕ) [Fact l.Prime] (s : Multiset (PadicAlgCl l))
    (hs : ∀ b ∈ s, IsIntegral ℤ b ∧ ‖b‖ = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, ∀ b ∈ s, ‖b ^ (m * k) - 1‖ < ‖(l : PadicAlgCl l)‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, le_rfl, fun k b hb => absurd hb (Multiset.notMem_zero b)⟩
  | cons a t ih =>
    obtain ⟨m, hm, hmt⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    obtain ⟨ha, ha1⟩ := hs a (Multiset.mem_cons_self a t)
    obtain ⟨n, hn, hna⟩ := exists_norm_pow_sub_one_lt_of_isIntegral l a ha ha1
    refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), fun k b hb => ?_⟩
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · rw [mul_assoc, pow_mul]
      refine (norm_pow_sub_one_le_ultrametric _ ?_ _).trans_lt hna
      rw [norm_pow, ha1, one_pow]
    · rw [show n * m * k = m * (n * k) by ring]
      exact hmt (n * k) b hb

theorem padicUnitsCommonPowerNearOne_holds : PadicSections.K.PadicUnitsCommonPowerNearOne := by
  intro l _ Q g s hQ hint hprod
  have hQ1 : ‖(Q : PadicAlgCl l)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l))]
    refine (PadicAlgCl.norm_extends l (Q : ℚ_[l])).trans ?_
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hQ
  have hle : ∀ b ∈ s, ‖b‖ ≤ 1 := fun b hb => norm_le_one_of_isIntegral_int₃ b (hint b hb)
  have hp : ‖s.prod‖ = 1 := by rw [hprod, norm_pow, hQ1, one_pow]
  have h1 := norm_eq_one_of_norm_prod_eq_one s hle hp
  obtain ⟨m, hm, h⟩ := exists_norm_pow_mul_sub_one_lt l s fun b hb => ⟨hint b hb, h1 b hb⟩
  exact ⟨m, hm, fun j _ b hb => h j b hb⟩

end Z
end PadicSections
