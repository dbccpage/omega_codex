import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.FrobeniusSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerCongruence
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.EvaluationSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.Points

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace EvalNormFactor

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums WordOperatorPolynomial FrobeniusInvariantSum TeichmullerCongruence RootsOfUnityEvalSum RationalPointsBijection
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

theorem eval_Hp {R : Type} [CommRing R] (c : R) (P : ℕ) (x : Fin 3 → ℕ) (w : R) :
    (BranchPolynomialPow c P x).eval w = (w ^ x 0 * (w - 1) ^ x 1 * (w - c) ^ x 2) ^ P := by
  simp [BranchPolynomialPow, fp, eval_pow, eval_mul, eval_sub, eval_X, eval_C, eval_one]

theorem fz_eq {k : Type} [Field k] (c : k) (a : Fin 3 → ℕ) :
    fz k c a = algebraMap k[X] (RatFunc k) (X ^ a 0 * (X - 1) ^ a 1 * (X - C c) ^ a 2) := by
  simp only [fz, map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem norm_part {k : Type} [Field k] [Fintype k] [CharP k p] (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om)
    (c : k) (f : ℕ) (hf : 1 ≤ f) (hq : Fintype.card k = p ^ f) (n m κ : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hκ : κ ≤ n) (a : Fin 3 → ℕ) (ha : ∀ w, a w + 1 ≤ Fintype.card k ^ n)
    (ha1 : 0 < a 1) (ha2 : 0 < a 2) (tt : 𝕂) (htt : ‖tt‖ ≤ 1)
    (htt' : tt = ∑ j ∈ Finset.range (3 * Fintype.card k ^ (κ - 1) + 1),
      (BranchPolynomialPow (om.om (algebraMap k (AlgebraicClosure k) c)) (Fintype.card k ^ (κ - 1))
        (fun w => a w * ∑ j ∈ Finset.range m, (Fintype.card k ^ n) ^ j)).coeff
          (j * (Fintype.card k ^ n) ^ m - j)) :
    ‖tt + sm (K := RatFunc k) k om (FourPuncturePlaces k c) (Fintype.card k ^ n) m (fz k c a)‖ ≤
      ‖(p : 𝕂) ^ κ‖ := by
  set q := Fintype.card k with hqdef
  set Q := q ^ n with hQdef
  set P := q ^ (κ - 1) with hPdef
  set E := ∑ j ∈ Finset.range m, Q ^ j with hEdef
  set x' : Fin 3 → ℕ := fun w => a w * E with hx'
  set γ := algebraMap k (AlgebraicClosure k) c with hγ
  set g := BranchPolynomialPow (om.om γ) P x' with hg
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := by rw [hq]; exact le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hQ2 : 2 ≤ Q := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hQm : Q ^ m = p ^ (f * n * m) := by rw [hQdef, hq, ← pow_mul, ← pow_mul, mul_assoc]
  have hQm2 : 1 < Q ^ m := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) Q)
  have hpQ : p ∣ Q ^ m := by
    rw [hQm]; exact dvd_pow_self p (by positivity)
  have hP : P = p ^ (f * (κ - 1)) := by rw [hPdef, hq, ← pow_mul]
  have hE1 : 1 ≤ E := by
    rw [hEdef]
    calc 1 = Q ^ 0 := (pow_zero Q).symm
      _ ≤ ∑ j ∈ Finset.range m, Q ^ j :=
        Finset.single_le_sum (f := fun j => Q ^ j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
  have hx'le : ∀ w, x' w + 1 ≤ Q ^ m := fun w => mul_geom_sum_add_one_le_pow Q m (a w) (by omega) (ha w)
  have hdeg : g.natDegree ≤ (Q ^ m - 1) * (3 * P) := by
    refine (natDegree_Hp_le _ _ _).trans ?_
    have h0 := hx'le 0
    have h1 := hx'le 1
    have h2 := hx'le 2
    have : x' 0 + x' 1 + x' 2 ≤ 3 * (Q ^ m - 1) := by omega
    calc P * (x' 0 + x' 1 + x' 2) ≤ P * (3 * (Q ^ m - 1)) := Nat.mul_le_mul_left P this
      _ = (Q ^ m - 1) * (3 * P) := by ring
  have hS := sum_eval om hQm2 hpQ g (3 * P) hdeg
  have htt2 : tt = ∑ j ∈ Finset.range (3 * P + 1), g.coeff ((Q ^ m - 1) * j) := by
    rw [htt']
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Nat.sub_one_mul, mul_comm j]
  rw [← htt2] at hS
  set Y := (NonzeroFrobeniusFixedRoots k (Q ^ m)).filter (fun y => y ≠ 1 ∧ y ≠ γ) with hY
  set T : AlgebraicClosure k → 𝕂 := fun y => om.om (y ^ x' 0 * (y - 1) ^ x' 1 * (y - γ) ^ x' 2)
    with hT
  have hγQ : γ ^ (Q ^ m) = γ := by
    rw [hγ, ← map_pow, hQdef, ← pow_mul, FiniteField.pow_card_pow]
  have hγP : γ ^ P = γ := by
    rw [hγ, ← map_pow, hPdef, FiniteField.pow_card_pow]
  have hsm : sm (K := RatFunc k) k om (FourPuncturePlaces k c) Q m (fz k c a) = ∑ y ∈ Y, T y := by
    unfold sm
    have hadd : ∀ u v : AlgebraicClosure k, (u + v) ^ (Q ^ m) = u ^ (Q ^ m) + v ^ (Q ^ m) := by
      intro u v; rw [hQm]; exact add_pow_char_pow u v p (f * n * m)
    have hkQ : ∀ b : k, (algebraMap k (AlgebraicClosure k) b) ^ (Q ^ m) =
        algebraMap k (AlgebraicClosure k) b := by
      intro b; rw [← map_pow, hQdef, ← pow_mul, FiniteField.pow_card_pow]
    have he : (Q ^ m - 1) / (Q - 1) = E := by rw [hEdef, Nat.geomSum_eq hQ2]
    rw [finsum_mem_eq_of_bijOn _ (bij c (Q ^ m) hQm2 hadd hkQ) (g := T)]
    · have hYs : FrobeniusPointsOffBranch c (Q ^ m) = ↑Y := by
        ext y
        simp only [FrobeniusPointsOffBranch, hY, Finset.coe_filter, mem_Fs hQm2, Set.mem_ofPred_eq]
        tauto
      rw [hYs, finsum_mem_coe_finset]
    · intro x hx
      rw [fz_eq, pts_val hx, he]
      simp only [hT, map_mul, map_pow, map_sub, aeval_X, map_one, aeval_C, hx', mul_pow, ← pow_mul]
      rfl
  have hP0 : P ≠ 0 := by rw [hP]; exact pow_ne_zero _ (by omega)
  have hvan : ∑ y ∈ NonzeroFrobeniusFixedRoots k (Q ^ m), g.eval (om.om y) = ∑ y ∈ Y, g.eval (om.om y) := by
    rw [hY, Finset.sum_filter_of_ne]
    intro y _ hne
    refine ⟨?_, ?_⟩
    · rintro rfl
      apply hne
      have hx1 : x' 1 ≠ 0 := by rw [hx']; exact Nat.mul_ne_zero (by omega) (by omega)
      rw [hg, eval_Hp, teichmuller_one₂, sub_self, zero_pow hx1]
      simp only [mul_zero, zero_mul]
      exact zero_pow hP0
    · rintro rfl
      apply hne
      have hx2 : x' 2 ≠ 0 := by rw [hx']; exact Nat.mul_ne_zero (by omega) (by omega)
      rw [hg, eval_Hp, sub_self, zero_pow hx2]
      simp only [mul_zero, zero_mul]
      exact zero_pow hP0
  have hfrob : ∑ y ∈ Y, T (y ^ P) = ∑ y ∈ Y, T y := by
    rw [hP]
    refine frob_sum (f * (κ - 1)) Y ?_ T
    intro y hy
    rw [hY, Finset.mem_filter, mem_Fs hQm2] at hy
    obtain ⟨⟨h0, hyQ⟩, h1, h2⟩ := hy
    rw [hY, Finset.mem_filter, mem_Fs hQm2, ← hP]
    refine ⟨⟨pow_ne_zero _ h0, by rw [← pow_mul, mul_comm, pow_mul, hyQ]⟩, ?_, ?_⟩
    · intro h
      apply h1
      have : (y - 1) ^ P = 0 := by rw [hP, sub_pow_char_pow, ← hP, h, one_pow, sub_self]
      exact sub_eq_zero.mp (pow_eq_zero_iff (by rw [hP]; positivity) |>.mp this)
    · intro h
      apply h2
      have : (y - γ) ^ P = 0 := by rw [hP, sub_pow_char_pow, ← hP, h, hγP, sub_self]
      exact sub_eq_zero.mp (pow_eq_zero_iff (by rw [hP]; positivity) |>.mp this)
  have hterm : ∀ y ∈ Y, ‖g.eval (om.om y) - T (y ^ P)‖ ≤ ‖(p : 𝕂)‖ ^ κ := by
    intro y hy
    rw [hY, Finset.mem_filter, mem_Fs hQm2] at hy
    have hyQ : y ^ (p ^ (f * n * m)) = y := by rw [← hQm]; exact hy.1.2
    have hγr : γ ^ (p ^ (f * n * m)) = γ := by rw [← hQm]; exact hγQ
    have hr : 1 ≤ f * n * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hk : ((y ^ P) ^ x' 0 * (y ^ P - 1) ^ x' 1 * (y ^ P - γ) ^ x' 2) =
        (y ^ x' 0 * (y - 1) ^ x' 1 * (y - γ) ^ x' 2) ^ P := by
      have e1 : y ^ P - 1 = (y - 1) ^ P := by rw [hP, sub_pow_char_pow, one_pow]
      have e2 : y ^ P - γ = (y - γ) ^ P := by
        conv_lhs => rw [← hγP]
        rw [hP, sub_pow_char_pow]
      rw [e1, e2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_mul, mul_comm P, mul_comm P, mul_comm P]
    simp only [hT]
    rw [hk, teichmuller_pow, hg, eval_Hp, hP]
    exact term om hA hr hyQ hγr (x' 0) (x' 1) (x' 2) (f * (κ - 1)) κ (by
      rcases Nat.eq_zero_or_pos κ with h | h
      · omega
      · have : κ - 1 ≤ f * (κ - 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega)
  have hkey : ‖∑ y ∈ NonzeroFrobeniusFixedRoots k (Q ^ m), g.eval (om.om y) - sm (K := RatFunc k) k om (FourPuncturePlaces k c) Q m (fz k c a)‖
      ≤ ‖(p : 𝕂)‖ ^ κ := by
    rw [hvan, hsm, ← hfrob, ← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hterm
  have hQ1 : (((Q ^ m - 1 : ℕ)) : 𝕂) = ((Q ^ m : ℕ) : 𝕂) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have e : tt + sm (K := RatFunc k) k om (FourPuncturePlaces k c) Q m (fz k c a) =
      ((Q ^ m : ℕ) : 𝕂) * tt -
        (∑ y ∈ NonzeroFrobeniusFixedRoots k (Q ^ m), g.eval (om.om y) - sm (K := RatFunc k) k om (FourPuncturePlaces k c) Q m (fz k c a)) := by
    rw [hS, hQ1]; ring
  rw [e, norm_pow]
  refine (ultrametric_norm_sub_le_max₁₅ _ _).trans (max_le ?_ hkey)
  rw [norm_mul, hQm, Nat.cast_pow, norm_pow]
  calc ‖(p : 𝕂)‖ ^ (f * n * m) * ‖tt‖ ≤ ‖(p : 𝕂)‖ ^ (f * n * m) * 1 :=
        mul_le_mul_of_nonneg_left htt (by positivity)
    _ = ‖(p : 𝕂)‖ ^ (f * n * m) := mul_one _
    _ ≤ ‖(p : 𝕂)‖ ^ κ := by
        refine pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt norm_p_lt) ?_
        have h1 : n ≤ n * m := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : n * m ≤ f * (n * m) := Nat.le_mul_of_pos_left _ (by omega)
        rw [mul_assoc]; omega

end EvalNormFactor
end Hzk
end G
end PadicSections
