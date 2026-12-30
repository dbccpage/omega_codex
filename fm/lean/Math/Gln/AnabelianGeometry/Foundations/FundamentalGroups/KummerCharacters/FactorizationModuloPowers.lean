import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.ConstantRationalFunctions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncOrderFactorization

open Polynomial IsDedekindDomain WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero RatFuncLinearPrimes

variable {k : Type} [Field k] [IsAlgClosed k]

theorem exists_divisor_wv_some_eq_exp (g : RatFunc k) (hg : g ≠ 0) :
    ∃ D : B.HDiv k (RatFunc k), ∀ u, wv (some u) g = exp (-(D (pl (some u)))) := by
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k (RatFunc k) isFunField).2.2.1 g hg
  refine ⟨D, fun u => ?_⟩
  obtain ⟨t, ht⟩ := exists_wv_eq_exp_neg_one (some u)
  have hu : B.IsUnif (pl (some u)) t := (isUnif_iff _ t).2 ht
  have h1 := hD _ t hu
  rw [← map_zpow₀] at h1
  rw [(pl_valuation_isEquiv_wv (some u)).eq_iff.1 h1, map_zpow₀, ht, ← exp_zsmul]
  simp

omit [IsAlgClosed k] in
theorem wv_some_X_sub_C_eq_ite (u : HeightOneSpectrum k[X]) (e : k) :
    wv (some u) (RatFunc.X - RatFunc.C e) = if u = ue e then exp (-1) else 1 := by
  split_ifs with h
  · rw [h]; exact wv_ue_X_sub_C_self e
  · by_contra h'; exact h ((wv_some_X_sub_C_ne_one_iff u e).1 h')

theorem fact (l : ℕ) (hl : 0 < l) {ι : Type} [Fintype ι] (c : ι → k) (hc : Function.Injective c)
    (g : RatFunc k) (hg : g ≠ 0)
    (hdiv : ∀ u : HeightOneSpectrum k[X], (∀ i, u ≠ ue (c i)) →
      ∃ d : ℤ, (l : ℤ) ∣ d ∧ wv (some u) g = exp (-d)) :
    ∃ (d : ι → ℤ) (Q : RatFunc k),
      g = (∏ i, (RatFunc.X - RatFunc.C (c i)) ^ (d i)) * Q ^ l := by
  obtain ⟨D, hD⟩ := exists_divisor_wv_some_eq_exp g hg
  set D'' := D.filter (fun V => V ≠ pl none ∧ ∀ i, V ≠ pl (some (ue (c i)))) with hD''
  have hdvd : ∀ V ∈ D''.support, (l : ℤ) ∣ D'' V := by
    intro V hV
    have hp : V ≠ pl none ∧ ∀ i, V ≠ pl (some (ue (c i))) := by
      by_contra hnp
      exact (Finsupp.mem_support_iff.1 hV) (Finsupp.filter_apply_neg (p := fun V => V ≠ pl none ∧ ∀ i, V ≠ pl (some (ue (c i)))) (f := D) hnp)
    obtain ⟨o, rfl⟩ := pl_surjective₃ V
    cases o with
    | none => exact absurd rfl hp.1
    | some u =>
      have hu : ∀ i, u ≠ ue (c i) := fun i h => hp.2 i (by rw [h])
      obtain ⟨e, he, hwe⟩ := hdiv u hu
      rw [hD u, exp_inj, neg_inj] at hwe
      rw [hD'', Finsupp.filter_apply_pos (p := fun V => V ≠ pl none ∧ ∀ i, V ≠ pl (some (ue (c i)))) (f := D) hp, hwe]
      exact he
  set Q : RatFunc k := ∏ V ∈ D''.support, gq (plE.symm V) ^ (D'' V / l) with hQ
  have hQl : Q ^ l = hh D'' := by
    rw [hQ, hh, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun V hV => ?_
    rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hdvd V hV)]
  set P : RatFunc k := ∏ i, (RatFunc.X - RatFunc.C (c i)) ^ (D (pl (some (ue (c i))))) with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (lin_ne_zero _)
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun V _ => zpow_ne_zero _ (placeFunction_gq_ne_zero _)
  have hwP : ∀ u, wv (some u) P =
      ∏ i, (if u = ue (c i) then exp (-(D (pl (some (ue (c i)))))) else 1) := by
    intro u
    rw [hP, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, wv_some_X_sub_C_eq_ite]
    split_ifs
    · rw [← exp_zsmul]; simp
    · simp
  have hg1 : ∀ u, wv (some u) (g / (P * Q ^ l)) = 1 := by
    intro u
    rw [map_div₀, map_mul, hQl, wv_some_hh_eq_exp_neg, hD u, hwP u]
    by_cases hex : ∃ i, u = ue (c i)
    · obtain ⟨i0, rfl⟩ := hex
      have hprod : ∏ i, (if ue (c i0) = ue (c i) then exp (-(D (pl (some (ue (c i)))))) else 1) =
          exp (-(D (pl (some (ue (c i0)))))) := by
        rw [Finset.prod_eq_single i0]
        · simp
        · intro i _ hi
          rw [if_neg]
          intro h
          exact hi (hc (ue_injective h)).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      have hD0 : D'' (pl (some (ue (c i0)))) = 0 :=
        Finsupp.filter_apply_neg (p := fun V => V ≠ pl none ∧ ∀ i, V ≠ pl (some (ue (c i)))) (f := D) (fun hp => hp.2 i0 rfl)
      rw [hprod, hD0, neg_zero, exp_zero, mul_one, div_self exp_ne_zero]
    · have hex' : ∀ i, u ≠ ue (c i) := fun i h => hex ⟨i, h⟩
      have hprod : ∏ i, (if u = ue (c i) then exp (-(D (pl (some (ue (c i)))))) else 1) = 1 :=
        Finset.prod_eq_one fun i _ => if_neg (hex' i)
      have hD1 : D'' (pl (some u)) = D (pl (some u)) := by
        refine Finsupp.filter_apply_pos (p := fun V => V ≠ pl none ∧ ∀ i, V ≠ pl (some (ue (c i)))) (f := D) ⟨fun h => ?_, fun i h => hex' i ?_⟩
        · exact absurd (projectiveLinePlace_inj h) (by simp)
        · exact Option.some_injective _ (projectiveLinePlace_inj h)
      rw [hprod, hD1, one_mul, div_self exp_ne_zero]
  obtain ⟨γ, hγ⟩ := ConstantRationalFunctions.const _ (fun b => hg1 (ue b))
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq γ hl
  refine ⟨fun i => D (pl (some (ue (c i)))), algebraMap k _ δ * Q, ?_⟩
  have hPQ : P * Q ^ l ≠ 0 := mul_ne_zero hP0 (pow_ne_zero _ hQ0)
  have h2 := div_mul_cancel₀ g hPQ
  rw [hγ, ← hδ, map_pow] at h2
  rw [← h2, mul_pow]
  ring

end RatFuncOrderFactorization
end G
end PadicSections
