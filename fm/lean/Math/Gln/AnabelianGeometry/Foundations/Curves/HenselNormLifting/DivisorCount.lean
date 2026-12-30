import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.EffectiveDegreeLemmas
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.CountStatementSeparating
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.NormDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V PadicSections.H

theorem divisor_eq_nsmul_sum_places_over (hRU : Api_RedUnit5G.{0}) : NormLiftZeroCountSeparating := by
  intro E _ O F _ _ Fb _ _ hset hall G hnd h t htA hfd hsep htr hfdb hsepb hrank n g W ta G0 f a
    hinj hW hpole hG0 hdeg hfA hfL hdivf ha hN
  classical
  have hEac : IsAlgClosed E := hset.1
  have hkac : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, hunifE, hdivE, -, -, -, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, -, -, hinfB, -, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  have exists_place_above₆ := fun i => fibre_reduction hRU hset hall G hnd h htA htr hrank hpole (a i)
  simp only [ha] at exists_place_above₆
  choose P hPz hPred hPuniq using fun i => (exists_place_above₆ i).2 (W i) (hW i)
  have hfr0 : G.red f ≠ 0 := by
    intro h0
    obtain ⟨W0⟩ := hinfB.nonempty
    obtain ⟨π, hπ⟩ := hunifB W0
    have e := hdivf W0 π hπ
    rw [h0, map_zero] at e
    exact zpow_ne_zero _ (Voc_unif_ne_zero W0 hπ) e.symm
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply hfr0
    rw [Defs_red_mem G G.A.zero_mem]
    exact map_zero G.res
  have hvf : G.A.valuation f = 1 := by
    refine le_antisymm ((G.A.valuation_le_one_iff f).2 hfA) (not_lt.1 fun hlt => hfr0 ?_)
    rw [Defs_red_mem G hfA]
    exact (G.res_eq_zero _).2 hlt
  obtain ⟨Df, hDf⟩ := hdivE f hf0
  have hRf := hRU E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd h f Df hfA hvf hDf
    (fun V _ => hall V)
  have hDfb := PadicSections.G.V.isDivOf_unique_of_exists_unif hunifB hRf hdivf
  have hZ0 : ∀ V, 0 ≤ (G0 + Df) V := fun V =>
    PadicSections.G.V.add_nonneg_of_inL_of_isDivOf hunifE (mem_riemannRochSpace_iff_inL₃.1 hfL) hDf V
  have hZred : G.redDiv2 h (G0 + Df) = n • ∑ i, Finsupp.single (W i) (1 : ℤ) := by
    rw [map_add, hDfb]; abel
  have hsupp : ∀ V, 0 < (G0 + Df) V → ∃ j, G.redPt2 h V (hall V) = W j := by
    intro V hV
    by_contra hc
    push Not at hc
    have h1 : G.redDiv2 h (G0 + Df) (G.redPt2 h V (hall V)) = 0 := by
      rw [hZred, Finsupp.smul_apply,
        PadicSections.G.V.sum_single_one_apply_eq_zero₂ W _ (fun j => Ne.symm (hc j)), smul_zero]
    rw [PadicSections.G.V.redDiv_apply_eq_sum_support G h hall] at h1
    have hVs : V ∈ (G0 + Df).support := Finsupp.mem_support_iff.2 (ne_of_gt hV)
    have h2 := Finset.single_le_sum (f := fun V' => if G.redPt2 h V' (hall V') =
        G.redPt2 h V (hall V) then (G0 + Df) V' else 0)
      (fun V' _ => by split_ifs; exacts [hZ0 V', le_rfl]) hVs
    simp only [if_pos rfl] at h2
    rw [h1] at h2
    exact absurd h2 (not_le.2 hV)
  have hWinj : Function.Injective W := by
    intro i j hij
    apply hinj
    have h1 := (hW i).1
    rw [hij] at h1
    exact eq_of_valuation_sub_algebraMap_lt_one₃ (W j) (G.red t) _ _ h1 (hW j).1
  have htV : ∀ i (V : HPlace E F), V.1.valuation (t - algebraMap E F (a i : E)) < 1 → t ∈ V.1 := by
    intro i V hV
    have e : t = (t - algebraMap E F (a i : E)) + algebraMap E F (a i : E) := by ring
    rw [e]
    exact add_mem ((V.1.valuation_le_one_iff _).1 hV.le) (V.2.1 _)
  have hG00 : ∀ i (V : HPlace E F), V.1.valuation (t - algebraMap E F (a i : E)) < 1 → G0 V = 0 := by
    intro i V hV
    by_contra hne
    exact hG0 V (htV i V hV) hne i ((exists_place_above₆ i).1 V hV)
  have hpt : ∀ i (V : HPlace E F), V.1.valuation (t - algebraMap E F (a i : E)) < 1 →
      0 < (G0 + Df) V → V = P i := by
    intro i V hV hpos
    obtain ⟨j, hj⟩ := hsupp V hpos
    have h1 := (exists_place_above₆ i).1 V hV
    rw [hj] at h1
    have e := eq_of_valuation_sub_algebraMap_lt_one₃ (W j) (G.red t) _ _ h1 (hW j).1
    have hij : i = j := hinj e
    subst hij
    exact hPuniq i V hV hj
  have ht : Transcendental E t := by
    intro hta
    obtain ⟨c, hc⟩ := G.fun_F.2.2 t hta
    have hcO : c ∈ O := (G.int_iff c).1 (hc ▸ htA)
    apply htr
    rw [← hc, Defs_red_mem G ((G.int_iff c).2 hcO), G.res_const c hcO]
    exact isAlgebraic_algebraMap _
  have hK := PadicSections.Y.isFunField_adjoin_transcendental₃ G.fun_F ht
  have hNdiv := isDivOf_norm hK G.fun_F f hf0 Df hDf
  have hvlt : ∀ (L : Type) [Field L] (A : ValuationSubring L) (x : L),
      A.valuation x < 1 ↔ x ∈ A ∧ (x = 0 ∨ x⁻¹ ∉ A) := by
    intro L _ A x
    constructor
    · intro hx
      refine ⟨(A.valuation_le_one_iff x).1 hx.le, ?_⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr fun hi => ?_
        have h1 := (A.valuation_le_one_iff _).2 hi
        rw [map_inv₀] at h1
        have h2 : 1 ≤ A.valuation x := by
          have hpos : 0 < A.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
          rw [inv_le_one₀ hpos] at h1
          exact h1
        exact absurd hx (not_lt.2 h2)
    · rintro ⟨hA, h0 | hi⟩
      · rw [h0, map_zero]; exact zero_lt_one
      · refine lt_of_le_of_ne ((A.valuation_le_one_iff x).2 hA) fun he => hi ?_
        apply (A.valuation_le_one_iff _).1
        rw [map_inv₀, he, inv_one]
  have hpolyM : ∀ (V : HPlace E F) (q : Polynomial E), t ∈ V.1 →
      Polynomial.eval₂ (algebraMap E F) t q ∈ V.1 := by
    intro V q htq
    rw [Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (V.2.1 _) (pow_mem htq _)
  have hnP : ∀ i, (n : ℤ) ≤ (G0 + Df) (P i) := by
    intro i
    set K := IntermediateField.adjoin E ({t} : Set F)
    set Pk := LNormA_res (F' := K) (P i) with hPk
    letI : Algebra Pk.1 F := ((algebraMap K F).comp (algebraMap Pk.1 K)).toAlgebra
    haveI : IsScalarTower Pk.1 K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI := place_isDiscreteValuationRing₂ hK Pk
    obtain ⟨π, hπ⟩ := (CBaseT_base E K hK).2.1 Pk
    have hv := hNdiv Pk π hπ
    set y : K := ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
    obtain ⟨q, hq⟩ := hN i
    have hnorm : Algebra.norm K f =
        (y - algebraMap E K (a i : E)) ^ n * Polynomial.eval₂ (algebraMap E K) y q := by
      apply (algebraMap K F).injective
      change ((Algebra.norm K f : K) : F) = _
      rw [hq, map_mul, map_pow, map_sub, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rfl
    have hmemK : ∀ x : K, x ∈ Pk.1 ↔ algebraMap K F x ∈ (P i).1 := fun x => LNormA_mem_res (P i) x
    have hya : Pk.1.valuation (y - algebraMap E K (a i : E)) < 1 := by
      rw [hvlt]
      have h1 := (hvlt F (P i).1 _).1 (hPz i)
      refine ⟨(hmemK _).2 ?_, ?_⟩
      · rw [map_sub, ← IsScalarTower.algebraMap_apply]; exact h1.1
      · rcases h1.2 with h0 | h0
        · left
          apply (algebraMap K F).injective
          rw [map_sub, ← IsScalarTower.algebraMap_apply, map_zero]; exact h0
        · right
          rw [hmemK, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply]; exact h0
    have hqy : Pk.1.valuation (Polynomial.eval₂ (algebraMap E K) y q) ≤ 1 := by
      rw [Pk.1.valuation_le_one_iff, hmemK, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq]
      exact hpolyM (P i) q (htV i (P i) (hPz i))
    have hle : Pk.1.valuation (Algebra.norm K f) ≤ Pk.1.valuation π ^ (n : ℤ) := by
      rw [hnorm, map_mul, map_pow, zpow_natCast]
      calc Pk.1.valuation (y - algebraMap E K (a i : E)) ^ n *
            Pk.1.valuation (Polynomial.eval₂ (algebraMap E K) y q)
          ≤ Pk.1.valuation (y - algebraMap E K (a i : E)) ^ n * 1 := by gcongr
        _ ≤ Pk.1.valuation π ^ n := by rw [mul_one]; exact pow_le_pow_left₀ zero_le' (hπ.2 _ hya) n
    rw [hv] at hle
    have hπ0 : 0 < Pk.1.valuation π := zero_lt_iff.2 (Voc_unif_ne_zero Pk hπ)
    have hnm := (zpow_le_zpow_iff_right_of_lt_one₀ hπ0 hπ.1).1 hle
    rw [divisor_norm_apply Pk Df] at hnm
    have hsum : ∑ Q ∈ Df.support.filter (fun Q => LNormA_res (F' := K) Q = Pk), Df Q = Df (P i) := by
      apply Finset.sum_eq_single (P i)
      · intro V hV hne
        have hVr := (Finset.mem_filter.1 hV).2
        have hVu : V.1.valuation (t - algebraMap E F (a i : E)) < 1 := by
          have h1 := (hvlt F (P i).1 _).1 (hPz i)
          have hmemV : ∀ x : K, algebraMap K F x ∈ V.1 ↔ algebraMap K F x ∈ (P i).1 := by
            intro x
            rw [← LNormA_mem_res V x, ← LNormA_mem_res (P i) x, hVr]
          have e1 : t - algebraMap E F (a i : E) = algebraMap K F (y - algebraMap E K (a i : E)) := by
            rw [map_sub, ← IsScalarTower.algebraMap_apply]; rfl
          rw [hvlt, e1, hmemV]
          refine ⟨by rw [← e1]; exact h1.1, ?_⟩
          rcases h1.2 with h0 | h0
          · left; rw [← e1]; exact h0
          · right; rw [← map_inv₀, hmemV, map_inv₀, ← e1]; exact h0
        have hG := hG00 i V hVu
        have hZ := hZ0 V
        rw [Finsupp.add_apply, hG, zero_add] at hZ
        by_contra hD
        have hpos : 0 < (G0 + Df) V := by
          rw [Finsupp.add_apply, hG, zero_add]; exact lt_of_le_of_ne hZ (Ne.symm hD)
        exact hne (hpt i V hVu hpos)
      · intro hPi
        by_contra hD
        exact hPi (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hD, rfl⟩)
    rw [hsum] at hnm
    rw [Finsupp.add_apply, hG00 i (P i) (hPz i), zero_add]
    exact hnm
  have hPinj : Function.Injective P := by
    intro i j hij
    apply hWinj
    rw [← hPred i, ← hPred j]
    simp only [hij]
  have hge : ∀ V, (n • ∑ i, Finsupp.single (P i) (1 : ℤ)) V ≤ (G0 + Df) V := by
    intro V
    by_cases hV : ∃ i, P i = V
    · obtain ⟨i, rfl⟩ := hV
      rw [Finsupp.smul_apply, PadicSections.G.V.sum_single_one_apply_self_of_injective P i hPinj, nsmul_eq_mul, mul_one]
      exact hnP i
    · push Not at hV
      rw [Finsupp.smul_apply, PadicSections.G.V.sum_single_one_apply_eq_zero₂ P V hV, smul_zero]
      exact hZ0 V
  have hdegDf : HDiv.deg Df = 0 := PadicSections.K.deg_principal_eq_zero E F G.fun_F Df ⟨f, hf0, hDf⟩
  have hdegY : HDiv.deg ((G0 + Df) - n • ∑ i, Finsupp.single (P i) (1 : ℤ)) = 0 := by
    change degHom E F _ = 0
    rw [map_sub, map_add]
    change HDiv.deg G0 + HDiv.deg Df - HDiv.deg (n • ∑ i, Finsupp.single (P i) (1 : ℤ)) = 0
    rw [hdeg, hdegDf, divisor_deg_smul_sum_single hall n g P]
    ring
  have hY := divisor_eq_zero_of_nonneg_of_deg_eq_zero hall _ (fun V => by
    rw [Finsupp.sub_apply]; exact sub_nonneg.2 (hge V)) hdegY
  refine ⟨P, hPred, ?_⟩
  have e : Df = n • ∑ i, Finsupp.single (P i) (1 : ℤ) - G0 := by
    have := sub_eq_zero.1 hY
    rw [← this]; abel
  rw [← e]
  exact hDf

end G
end PadicSections
