import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceDigitWords
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.WittVectorIntegrality

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

private theorem foldl_letter_operator_apply_mem_lattice {W : Type} [CommRing W] {pp : W} {Sg : Type}
    (Md : TruncatedWittModel.Model W pp Sg) (hL : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ) (κ : ℕ)
    (u : List Sg) : ∀ (B : Module.End (TruncatedWittModel.PowerQuotientRing W pp κ) (Md.A κ)), (∀ x ∈ Md.L κ, B x ∈ Md.L κ) →
      ∀ x ∈ Md.L κ, (u.foldl (fun B d => Md.T d κ * B) B) x ∈ Md.L κ := by
  induction u with
  | nil => intro B hB x hx; exact hB x hx
  | cons a u ih =>
      intro B hB x hx
      exact ih _ (fun y hy => by rw [Module.End.mul_apply]; exact hL a κ _ (hB y hy)) x hx

private theorem word_operator_pow_apply_mem_lattice {W : Type} [CommRing W] {pp : W} {Sg : Type}
    (Md : TruncatedWittModel.Model W pp Sg) (hL : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ) (κ : ℕ)
    (u : List Sg) (m : ℕ) : ∀ x ∈ Md.L κ, (Md.ModelWordOperator κ u ^ m) x ∈ Md.L κ := by
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (foldl_letter_operator_apply_mem_lattice Md hL κ u 1 (fun y hy => by simpa using hy) x hx)

theorem sourceWordBoundsWithConstant_of_matrix_twist (hM : HSrcMat) (hT : HSrcTw) : SourceWordBoundsWithConstant := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  obtain ⟨C, R, c0, hSR⟩ := hM p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  refine ⟨C, R, c0, fun m hm => ?_⟩
  obtain ⟨K1, hK1⟩ := hSR m hm
  refine ⟨K1, fun ka hka => ?_⟩
  obtain ⟨wep, wj, s1, s2, s3, s4, s5, s6, s7, s8, hsrc⟩ := hK1 ka hka
  refine ⟨wep, wj, s1, s2, s3, s4, s5, s6, s7, s8, ?_⟩
  intro f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta c hN hpat
  obtain ⟨s, b, hsR, hb1, hbC, hb⟩ := hsrc f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta c hN hpat
  have hpat' := hpat
  dsimp only [DigitBackgroundSet.IsWordPattern] at hpat'
  obtain ⟨hn0, -, -, -, hd, -⟩ := hpat'
  set n := i.factorial with hn
  have hn1 : 1 ≤ n := Nat.factorial_pos i
  have hkan : ka ≤ n := le_trans hn₀ hn0
  set y := algebraMap X.k (AlgebraicClosure X.k) (∏ w, X.cw w ^ (aOf X n d w).val) with hy
  have hy0 : y ≠ 0 := by
    rw [hy]
    refine (map_ne_zero _).mpr ?_
    exact Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hX.2.2.2.2.2.2.2.2.2.1 w)
  have hca : ‖om.om y‖ = 1 := by
    obtain ⟨e, he, hr⟩ := om.root y hy0
    have hN' : p ^ e - 1 ≠ 0 := by
      have h2' : 2 ≤ p ^ e := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (Fact.out : p.Prime).pos he
      omega
    have h1' : ‖om.om y‖ ^ (p ^ e - 1) = 1 := by rw [← norm_pow, hr, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN').mp h1'
  refine ⟨s, fun j => om.om y * b j, hsR, ?_, ?_, ?_⟩
  · intro j; rw [norm_mul, hca, one_mul]; exact hb1 j
  · intro j; rw [norm_mul, hca, one_mul]; exact hbC j
  intro m' hm'
  have hq : 0 < qq X := by have := PadicSections.G.WittIntegralReciprocalRoots.q_gt_two p X hX; omega
  let u : List (LetterTuple X) := (List.range n).map (fun x idx => ⟨uL X n d x idx, by
    unfold uL; exact Nat.mod_lt _ hq⟩)
  have hu : HasSourceDigitLetters u (uW X n d) := by
    unfold HasSourceDigitLetters uW
    simp only [u, List.map_map]
    rfl
  have hst : ∀ x ∈ Md.L ka, (Md.ModelWordOperator ka u ^ m') x ∈ Md.L ka :=
    word_operator_pow_apply_mem_lattice Md h1.2.1 ka u m'
  obtain ⟨tt1, htr1, hb'⟩ := hb m' hm' u hu hst
  obtain ⟨tt2, htr2, hT'⟩ := hT p K X hX om Md h1 h3 n d hn1 hd ka hkan u hu m' hm' hst
  have hdiff : ‖(tt2 : PadicAlgCl p) - tt1‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖ := by
    have he : Ideal.Quotient.mk _ tt2 = Ideal.Quotient.mk _ tt1 := htr2.symm.trans htr1
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    have hz' : (tt2 : PadicAlgCl p) - tt1 = (p : PadicAlgCl p) ^ ka * (z : PadicAlgCl p) := by
      have := congrArg (fun v : WittRingOfSource X om => (v : PadicAlgCl p)) hz
      simpa using this
    rw [hz', norm_mul]
    have hz1 : ‖(z : PadicAlgCl p)‖ ≤ 1 := PadicSections.G.WittIntegralReciprocalRoots.wittVectorsIntegral_holds p X.k om (qq X) _ z.2
    calc ‖(p : PadicAlgCl p) ^ ka‖ * ‖(z : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖ * 1 :=
          mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
      _ = _ := mul_one _
  have hps : NewtonIdentityPowerSums.ps (fun j => om.om y * b j) m' = om.om y ^ m' * NewtonIdentityPowerSums.ps b m' := by
    unfold NewtonIdentityPowerSums.ps
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  have hcm : ‖om.om y ^ m'‖ = 1 := by rw [norm_pow, hca, one_pow]
  rw [hps]
  have key : - sm (K := K) X.k om X.S (qq X ^ n) m' (ba X n (aOf X n d)) - om.om y ^ m' * NewtonIdentityPowerSums.ps b m' =
      (- sm (K := K) X.k om X.S (qq X ^ n) m' (ba X n (aOf X n d)) - om.om y ^ m' * (tt2 : PadicAlgCl p)) +
      (om.om y ^ m' * ((tt2 : PadicAlgCl p) - tt1) + om.om y ^ m' * ((tt1 : PadicAlgCl p) - NewtonIdentityPowerSums.ps b m')) := by
    ring
  rw [key]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hT' ?_)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, hcm, one_mul]; exact hdiff
  · rw [norm_mul, hcm, one_mul]; exact hb'

end WordOperatorStatements
end G
end PadicSections
