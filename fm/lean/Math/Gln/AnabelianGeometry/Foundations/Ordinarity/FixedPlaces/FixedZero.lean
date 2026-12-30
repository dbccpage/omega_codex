import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.OddPeriodPoint
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.FibreFrobenius

universe u

namespace PadicSections
namespace O

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

open Classical in
theorem exists_zero_fixed_by_coprime_iterate (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hdeg1 : ∀ V : HPlace k F, V.deg = 1)
    {P0 : HPlace k F} {n : ℤ} (hn : 1 ≤ n) (hodd : Odd n) {w : F}
    (hw1 : InL (Finsupp.single P0 n) w) (hw0 : ¬ InL (Finsupp.single P0 (n - 1)) w)
    {q : ℕ} (hq : q.Prime) (hnq : n < q) (pi : ConstantPreservingAut₃ k F) (Q : ℕ)
    (hpi : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ Q)) (hpw : pi.σ w = w)
    {l : ℕ} (hl : Nat.Coprime l (2 * q)) {y : k} (hy : y ^ (Q ^ l) = y) :
    ∃ V : HPlace k F, V.1.valuation (w - algebraMap k F y) < 1 ∧
      ∃ b : ℕ, 0 < b ∧ Nat.Coprime b (2 * q) ∧ (HPlace.push pi)^[b] V = V := by
  set D : HDiv k F := ChosenDivisorOf (w - algebraMap k F y) with hDdef
  set S := D.support.erase P0 with hSdef
  have hord := chosenDivisorOf_sub_const_pole_and_nonneg hu hdiv hn hw1 hw0 y
  rw [← hDdef] at hord
  have hinj : Function.Injective ((HPlace.push pi)^[l]) := (HPlace.push_injective pi).iterate l
  have hm : ∀ V ∈ S, D ((HPlace.push pi)^[l] V) = D V := by
    intro V _
    have := chosenDivisorOf_sub_const_pow_iterate_push hu hdiv hn hw1 hw0 pi Q hpi hpw y V l
    rwa [hy] at this
  have hS : ∀ V ∈ S, (HPlace.push pi)^[l] V ∈ S := by
    intro V hV
    have hm' := hm V hV
    rw [hSdef, Finset.mem_erase, Finsupp.mem_support_iff] at hV ⊢
    refine ⟨fun h => ?_, by rw [hm']; exact hV.2⟩
    rw [h, hord.1] at hm'
    have := hord.2 V hV.1
    omega
  have hsum := sum_chosenDivisorOf_sub_const_zeros hu hdiv hn hw1 hw0 hdp hdeg1 y
  rw [← hDdef, ← hSdef] at hsum
  obtain ⟨V, hV, hp, hp0, hpc, hfix⟩ := exists_odd_minimalPeriod_of_odd_sum hinj S hS D hm (hsum ▸ hodd)
  have hcard : (S.card : ℤ) ≤ n := by
    rw [← hsum]
    have := Finset.card_nsmul_le_sum S D 1 (fun V hV => by
      rw [hSdef, Finset.mem_erase, Finsupp.mem_support_iff] at hV
      have := hord.2 V hV.1
      omega)
    simpa using this
  set p := Function.minimalPeriod ((HPlace.push pi)^[l]) V with hpdef
  have hpq : p < q := by
    have : (p : ℤ) ≤ S.card := by exact_mod_cast hpc
    omega
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, Nat.coprime_zero_left] at hl
      have := hq.two_le
      omega
    · exact h
  have hcq : Nat.Coprime p q :=
    ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h => absurd (Nat.le_of_dvd hp0 h) (by omega)).symm
  refine ⟨V, valuation_sub_const_lt_one_of_mem_support_erase hu hdiv hn hw1 hw0 y V hV, l * p, Nat.mul_pos hl0 hp0,
    Nat.Coprime.mul_left hl (Nat.Coprime.mul_right (Nat.coprime_two_right.2 hp) hcq), ?_⟩
  rw [Function.iterate_mul]
  exact hfix

end O
end PadicSections
