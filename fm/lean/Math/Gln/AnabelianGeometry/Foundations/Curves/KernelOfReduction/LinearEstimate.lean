import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReduction
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReductionFromUnits
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.NormalisationStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscStatements

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

open Classical in
theorem reductionKernelLinearEstimate_of_discProducts (hRU : Api_RedUnit5G.{0}) (hB : CurveBasicProperties.{0}) (hD5 : Api_Disc5G.{0})
    (hOpt : OptimalConstantMultiple) (hVal : DiscProductValuations) (hNorm : DiscProductNormalization) :
    ReductionKernelLinearEstAlgClosed := by
  intro E _ O F _ _ Fb _ _ hE hR hcl G hND h g P0 hP0 t hinj hL tD tU t0 m n Q x m' n' A B W u
    α β rh hQd hQR hQx hAB hWu hαβ hrh0 hrh1 hxρ hαβρ hnαβ hprin i0
  have : IsAlgClosed E := hcl.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hcl.2.2.2.1
  obtain ⟨-, hUb, -, -, -, -, -⟩ := hB (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  obtain ⟨f, hf0, hfD⟩ := hprin
  obtain ⟨K0, hK0, hfA, hf1, hfr⟩ := hNorm E O F Fb hcl hR G hND h g P0 hP0 m n Q m' n' A B W
    hQd hQR hAB f hf0 hfD
  obtain ⟨l, c, gg, hl0, hggA, hlf, hc1, hcg⟩ := hOpt E O F Fb hcl hR G hND _ hfA hf1 hfr
  have hval := hVal E O F Fb hcl hR G hND h g P0 hP0 t hinj tD tU t0 m n Q x m' n' A B W u α β
    hQd hQR hQx hAB hWu hαβ f hf0 hfD
  have hρ1 : G.A.valuation (algebraMap E F rh) < 1 := (valuation_algebraMap_lt_one_iff₅ G rh).2 hrh1
  have hcA1 : G.A.valuation (algebraMap E F c) < 1 := (valuation_algebraMap_lt_one_iff₅ G c).2 hc1
  have hρ20 : rh ^ 2 ≠ 0 := pow_ne_zero 2 hrh0
  have htA : ∀ i, t i ∈ G.A := fun i => (tD i).1
  have htr : ∀ i, G.red (t i) ≠ 0 := fun i h0 => Voc_unif_ne_zero _ (tU i) (by rw [h0, map_zero])
  have ht1 : ∀ i, G.A.valuation (t i) = 1 := fun i => valuation_eq_one_of_red_ne_zero₃ G (htA i) (htr i)
  have hβO : ∀ j, β j ∈ O := by
    intro j
    obtain ⟨io, hio, -⟩ := hD5 E O F Fb hcl hR G hND (W j) (hWu j).1 (u j) (hWu j).2.1 (hWu j).2.2
    exact (hio.2.2.2.1 (B j) (hAB j).2.1 (hAB j).2.2.2 (β j) (hαβ j).2).1
  have huA : ∀ j, u j ∈ G.A := fun j => (hWu j).2.1.1
  have hub1 : ∀ j, G.A.valuation (u j - algebraMap E F (β j)) = 1 := fun j =>
    valuation_eq_one_of_red_ne_zero₃ G (sub_mem (huA j) ((G.int_iff _).2 (hβO j)))
      (red_sub_ne G (W j) (huA j) (hWu j).2.2 (hβO j))
  have hy1 : ∀ p : Fin m × Fin g, G.A.valuation (algebraMap E F (x p.1 p.2) * (t p.2)⁻¹) ≤
      G.A.valuation (algebraMap E F rh) := by
    intro p
    rw [map_mul, map_inv₀, ht1, inv_one, mul_one]
    exact (valuation_algebraMap_le_iff₃ G _ _ hrh0).2 (hxρ p.1 p.2)
  have hy2 : ∀ j, G.A.valuation (algebraMap E F (α j - β j) * (u j - algebraMap E F (β j))⁻¹) ≤
      G.A.valuation (algebraMap E F rh) := by
    intro j
    rw [map_mul, map_inv₀, hub1, inv_one, mul_one]
    exact (valuation_algebraMap_le_iff₃ G _ _ hrh0).2 (hαβρ j)
  have hW : ∀ (W' : HPlace (IsLocalRing.ResidueField O) Fb) (s : E) (Y : F), Y ∈ G.A →
      G.A.valuation (algebraMap E F s) < 1 →
      (∑ p : Fin m × Fin g, (((if G.redPt2 h (P0 p.2) (hP0 p.2) = W' then n p.1 else 0 : ℤ) : F) *
          (algebraMap E F (x p.1 p.2) * (t p.2)⁻¹))) = algebraMap E F s * Y →
      (G.red Y ∉ W'.1 → G.A.valuation (algebraMap E F s) ≤
          max (G.A.valuation (algebraMap E F c)) (G.A.valuation (algebraMap E F rh) ^ 2)) ∧
      (G.A.valuation (algebraMap E F s) ≤ G.A.valuation (algebraMap E F c) →
        G.A.valuation (algebraMap E F rh) ^ 2 < G.A.valuation (algebraMap E F c) →
        W'.1.valuation (G.red gg) ≤ max 1 (W'.1.valuation (G.red Y))) := by
    intro W' s Y hY hs hS1
    have hvW := hval W'
    have hE1 := valuation_prod_one_sub_zpow_sub_le_sq G.A Finset.univ
      (fun p : Fin m × Fin g => algebraMap E F (x p.1 p.2) * (t p.2)⁻¹)
      (fun p => if G.redPt2 h (P0 p.2) (hP0 p.2) = W' then n p.1 else 0) hρ1 (fun p _ => hy1 p)
    have hE2 := valuation_prod_one_sub_zpow_sub_le_sq G.A Finset.univ
      (fun j => algebraMap E F (α j - β j) * (u j - algebraMap E F (β j))⁻¹)
      (fun j => if W j = W' then n' j else 0) hρ1 (fun j _ => hy2 j)
    beta_reduce at hE1 hE2
    rw [hS1] at hE1
    set P1 := ∏ p : Fin m × Fin g, (1 - algebraMap E F (x p.1 p.2) * (t p.2)⁻¹) ^
      (if G.redPt2 h (P0 p.2) (hP0 p.2) = W' then n p.1 else 0) with hP1
    set P2 := ∏ j : Fin m', (1 - algebraMap E F (α j - β j) * (u j - algebraMap E F (β j))⁻¹) ^
      (if W j = W' then n' j else 0) with hP2
    set S2 := ∑ j : Fin m', (((if W j = W' then n' j else 0 : ℤ)) : F) *
      (algebraMap E F (α j - β j) * (u j - algebraMap E F (β j))⁻¹) with hS2
    have hS2s : G.A.valuation S2 ≤ G.A.valuation (algebraMap E F rh) ^ 2 := by
      apply Valuation.map_sum_le
      intro j _
      split_ifs with hj
      · calc G.A.valuation (((n' j : ℤ) : F) *
              (algebraMap E F (α j - β j) * (u j - algebraMap E F (β j))⁻¹)) =
            G.A.valuation (algebraMap E F ((n' j : E) * (α j - β j))) := by
              rw [map_mul (algebraMap E F), map_intCast, ← mul_assoc,
                map_mul G.A.valuation (((n' j : ℤ) : F) * algebraMap E F (α j - β j)), map_inv₀,
                hub1, inv_one, mul_one]
          _ ≤ G.A.valuation (algebraMap E F (rh ^ 2)) :=
            (valuation_algebraMap_le_iff₃ G _ _ hρ20).2 (by rw [map_pow]; exact hnαβ j)
          _ = _ := by rw [map_pow, map_pow]
      · simp
    have hP2v : G.A.valuation P2 = 1 := by
      rw [hP2, map_prod]
      exact Finset.prod_eq_one fun j _ => valuation_one_sub_zpow_eq_one G.A (hy2 j) hρ1 _
    have hP1v : G.A.valuation P1 = 1 := by
      rw [hP1, map_prod]
      exact Finset.prod_eq_one fun p _ => valuation_one_sub_zpow_eq_one G.A (hy1 p) hρ1 _
    have hsY : G.A.valuation (algebraMap E F s * Y) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hs.le ((G.A.valuation_le_one_iff _).2 hY)
    have hest : G.A.valuation (P1 * P2 - (1 - algebraMap E F s * Y)) ≤
        G.A.valuation (algebraMap E F rh) ^ 2 := by
      have e : P1 * P2 - (1 - algebraMap E F s * Y) = (P1 - (1 - algebraMap E F s * Y)) * P2 +
          (1 - algebraMap E F s * Y) * ((P2 - (1 - S2)) - S2) := by ring
      rw [e]
      apply Valuation.map_add_le
      · rw [map_mul, hP2v, mul_one]; exact hE1
      · rw [map_mul]
        calc _ ≤ 1 * G.A.valuation (algebraMap E F rh) ^ 2 :=
              mul_le_mul' (Valuation.map_sub_le _ (by rw [map_one]) hsY)
                (Valuation.map_sub_le _ hE2 hS2s)
          _ = _ := one_mul _
    have hreg : ∀ V : HPlace E F, G.RedAt V W' →
        (1 + algebraMap E F c * gg) * (P1 * P2)⁻¹ ∈ V.1 := by
      intro V hV
      have hv := hvW V hV
      have hfv : V.1.valuation f ≠ 0 := (Valuation.ne_zero_iff _).2 hf0
      rw [← hlf, ← V.1.valuation_le_one_iff, map_mul, map_inv₀, map_mul, map_mul,
        place_valuation_algebraMap_eq_one₂₅ V hl0, place_valuation_algebraMap_eq_one₂₅ V hK0, one_mul, one_mul, ← hv,
        mul_inv_cancel₀ hfv]
    exact residue_disc_local_linear_estimate G W' (fun a ha hr => red_mem_place_of_regular_of_reductionOfUnits hRU hB hcl hR G hND h W' a ha hr)
      hcA1 hggA (by rw [map_mul, hP1v, hP2v, one_mul]) hY hs hρ1 hest hreg
  have hS1 : ∀ i1 : Fin g, (∑ p : Fin m × Fin g,
      (((if G.redPt2 h (P0 p.2) (hP0 p.2) = G.redPt2 h (P0 i1) (hP0 i1) then n p.1 else 0 : ℤ) : F) *
        (algebraMap E F (x p.1 p.2) * (t p.2)⁻¹))) =
      algebraMap E F (∑ a, (n a : E) * x a i1) * (t i1)⁻¹ := by
    intro i1
    rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Finset.sum_eq_single i1]
    · rw [if_pos rfl, map_mul, map_intCast]; ring
    · intro i _ hi; rw [if_neg (fun he => hi (hinj he))]; simp
    · intro h'; exact absurd (Finset.mem_univ i1) h'
  have hsv : ∀ i1, G.A.valuation (algebraMap E F (∑ a, (n a : E) * x a i1)) ≤
      G.A.valuation (algebraMap E F rh) := by
    intro i1
    rw [map_sum]
    apply Valuation.map_sum_le
    intro a _
    rw [map_mul, map_intCast]
    calc _ ≤ 1 * G.A.valuation (algebraMap E F rh) :=
          mul_le_mul' (valuation_intCast_le_one₄ G.A _) ((valuation_algebraMap_le_iff₃ G _ _ hrh0).2 (hxρ a i1))
      _ = _ := one_mul _
  have hYn : ∀ i1, G.red (t i1)⁻¹ ∉ (G.redPt2 h (P0 i1) (hP0 i1)).1 := by
    intro i1 hmem
    rw [(inv_mem_and_red_inv₃ G (ht1 i1)).2] at hmem
    have h1 := ((G.redPt2 h (P0 i1) (hP0 i1)).1.valuation_le_one_iff _).2 hmem
    rw [map_inv₀] at h1
    have hne := Voc_unif_ne_zero _ (tU i1)
    exact absurd h1 (not_le.2 ((one_lt_inv₀ (pos_iff_ne_zero.2 hne)).2 (tU i1).1))
  have hWi := fun i1 => hW (G.redPt2 h (P0 i1) (hP0 i1)) _ _ (inv_mem_and_red_inv₃ G (ht1 i1)).1
    (lt_of_le_of_lt (hsv i1) hρ1) (hS1 i1)
  have ha := fun i1 => (hWi i1).1 (hYn i1)
  rw [← map_pow, ← valuation_algebraMap_le_iff₃ G _ _ hρ20, map_pow, map_pow]
  by_cases hcr : G.A.valuation (algebraMap E F c) ≤ G.A.valuation (algebraMap E F rh) ^ 2
  · exact le_trans (ha i0) (max_le hcr le_rfl)
  exfalso
  replace hcr := not_le.1 hcr
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hcr; exact not_lt.2 zero_le hcr
  obtain ⟨-, hgnc⟩ := hcg.resolve_left hc0
  have hmem : G.red gg ∈ LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ)) := by
    apply Submodule.subset_span
    intro W' τ hτ
    rw [Finsupp.finsetSum_apply]
    by_cases hex : ∃ i1, G.redPt2 h (P0 i1) (hP0 i1) = W'
    · obtain ⟨i1, rfl⟩ := hex
      have hsum : (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ)
          (G.redPt2 h (P0 i1) (hP0 i1))) = 1 := by
        rw [Finset.sum_eq_single i1]
        · rw [Finsupp.single_apply, if_pos rfl]
        · intro i _ hi; rw [Finsupp.single_apply, if_neg (fun he => hi (hinj he))]
        · intro h'; exact absurd (Finset.mem_univ i1) h'
      rw [hsum]
      have hb := (hWi i1).2 (le_trans (ha i1) (max_le le_rfl hcr.le)) hcr
      rw [(inv_mem_and_red_inv₃ G (ht1 i1)).2, map_inv₀, unif_eqG (tU i1) hτ] at hb
      have hne := Voc_unif_ne_zero _ hτ
      calc _ ≤ max 1 ((G.redPt2 h (P0 i1) (hP0 i1)).1.valuation τ)⁻¹ := hb
        _ = ((G.redPt2 h (P0 i1) (hP0 i1)).1.valuation τ)⁻¹ :=
            max_eq_right ((one_lt_inv₀ (pos_iff_ne_zero.2 hne)).2 hτ.1).le
        _ = _ := (zpow_neg_one _).symm
    · simp only [not_exists] at hex
      have hsum : (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ) W') = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Finsupp.single_apply, if_neg (hex i)]
      rw [hsum, neg_zero, zpow_zero]
      have hb := (hW W' 0 0 G.A.zero_mem (by rw [map_zero, map_zero]; exact zero_lt_one)
        (by rw [map_zero, zero_mul]
            exact Finset.sum_eq_zero fun p _ => by rw [if_neg (hex p.2)]; simp)).2
        (by rw [map_zero, map_zero]; exact zero_le) hcr
      have hr0 : G.red (0 : F) = 0 :=
        (red_eq_zero_iff_valuation_lt_one G G.A.zero_mem).2 (by rw [map_zero]; exact zero_lt_one)
      rw [hr0, map_zero, max_eq_left zero_le] at hb
      exact hb
  have h1mem : (1 : Fb) ∈ LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ)) := by
    apply Submodule.subset_span
    intro W' τ hτ
    rw [map_one]
    have hnn : 0 ≤ (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ)) W' := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
    rw [hk, zpow_neg, zpow_natCast]
    have hne := Voc_unif_ne_zero _ hτ
    exact (one_le_inv₀ (pow_pos (pos_iff_ne_zero.2 hne) k)).2 (pow_le_one₀ zero_le hτ.1.le)
  have hnz : (⟨1, h1mem⟩ : LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    exact one_ne_zero this
  obtain ⟨γ, hγ⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).1 hL ⟨_, hmem⟩
  apply hgnc γ
  have hγ' : γ • (1 : Fb) = G.red gg := congrArg Subtype.val hγ
  rw [← hγ', Algebra.smul_def, mul_one]

end V
end G
end PadicSections
