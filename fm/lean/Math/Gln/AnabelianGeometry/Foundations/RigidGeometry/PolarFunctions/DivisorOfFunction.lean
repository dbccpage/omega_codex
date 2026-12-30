import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.RegularityStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.OffCentresStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.CentreStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.OneDiscOnePoint
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.ShiftedSeriesProduct
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem series_order_bound_regular_of (hN : N1) (hC : DiscParameterDivision) (hD : DiscPointsDistinct) (hQ0 : UniquePlaceOverCentre) : SeriesOrderBoundRegular := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd K _ C h1 h2 Q hval ι _ jj yy m hy x0 hx0 y0 hy0 hu hu' hrel
    f0 hSr hreg i W t ht
  haveI : CompleteSpace B := Y.tt.1.ul.1.2.1
  haveI : IsUltrametricDist B := Y.tt.1.ul.1.1
  obtain ⟨hN1, -, -⟩ := hN K C.toCe
  obtain ⟨v, hv1, hyv, -, hvB⟩ := hN1 y0 hu'
  have hvB' : v ∈ C.B := hvB hy0
  have hx0e : x0 = (∏ s, C.pt (jj s) (yy s) ^ m s) * v := by rw [hrel, mul_assoc, hyv, mul_one]
  have hser : ∀ j : Fin (r + 1), ∃ (N : ℕ) (h : L (X.w j).1), ∃ s : L (X.w j).1 → PowerSeries B, IsDiscSeriesMap X B L rd Q j s ∧
      h ∈ DiscRegularSpan X B L j ∧ algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) ^ N * f0 (X.w j).1 = h ∧
      PowerSeries.X ^ (∑ s', m s' * (if jj s' = j then 1 else 0)) * s h =
        PowerSeries.X ^ N * ((∏ s', (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s') * LaurentSeriesAtDisc.Lam C.toLr j 0 v) := by
    intro j
    obtain ⟨s, hA⟩ := exists_disc_series_map_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hval j
    obtain ⟨N, q, cs, xs, hxs, hid, hco⟩ := hSr j
    obtain ⟨a1, -, a3, a4, -, -, -, -⟩ := id hA
    have hmem : ∀ e, algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs e)) ∈ DiscRegularSpan X B L j :=
      fun e => Submodule.subset_span ⟨xs e, hxs e, rfl⟩
    have hs0 : s 0 = 0 := by
      have h := (a3 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)).2.1
      rw [add_zero] at h
      exact left_eq_add.1 h
    have hslin : ∀ T : Finset (Fin q), s (∑ e ∈ T, cs e • algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs e))) =
        ∑ e ∈ T, cs e • DiscPowerSeries X rd j (xs e) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using hs0
      | insert e T he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he,
          (a3 _ (Submodule.smul_mem _ _ (hmem e)) _ (Submodule.sum_mem _ fun e' _ => Submodule.smul_mem _ _ (hmem e'))).2.1,
          a4 _ _ (hmem e), a1 _ (hxs e), ih]
    refine ⟨N, _, s, hA, Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (hmem e), hid, ?_⟩
    have hlamN : LaurentSeriesAtDisc.Lam C.toLr j N x0 = s (∑ e, cs e • algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs e))) := by
      rw [hslin]
      ext n
      simp only [LaurentSeriesAtDisc.Lam, PowerSeries.coeff_mk]
      rw [show C.toLr.co x0 j ((n : ℤ) - N) = C.co x0 j ((n : ℤ) - N) from rfl, hco, if_neg (by omega)]
      congr 2
      omega
    have hpolN : LaurentSeriesAtDisc.HasPolarOrderLe C.toLr j x0 N := by
      intro n hn
      show C.co x0 j n = 0
      rw [hco, if_pos (by omega)]
    have hpolv : LaurentSeriesAtDisc.HasPolarOrderLe C.toLr j v 0 := by
      intro n hn
      have h := congrFun ((C.ft v).2.1.1 hvB') (j, (-n - 1).toNat)
      simp only [po] at h
      have e : (-((((-n - 1).toNat : ℕ) : ℤ) + 1)) = n := by omega
      rw [e] at h
      exact h
    have hpt : ∀ s', LaurentSeriesAtDisc.HasPolarOrderLe C.toLr j (C.pt (jj s') (yy s')) (if jj s' = j then 1 else 0) := by
      intro s'
      by_cases hs : jj s' = j
      · rw [if_pos hs, hs]; exact LaurentSeriesAtDisc.hasPolarOrderLe_pt_self C.toLr j _
      · rw [if_neg hs]; exact LaurentSeriesAtDisc.hasPolarOrderLe_pt_of_ne C.toLr j (Ne.symm hs) _
    have hlampt : ∀ s', LaurentSeriesAtDisc.Lam C.toLr j (if jj s' = j then 1 else 0) (C.pt (jj s') (yy s')) =
        if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1 := by
      intro s'
      by_cases hs : jj s' = j
      · rw [if_pos hs, if_pos hs, hs, LaurentSeriesAtDisc.lam_pt_same, DiscPolarProducts.lin_eq]
      · rw [if_neg hs, if_neg hs]; exact LaurentSeriesAtDisc.lam_pt_other C.toLr j (Ne.symm hs) _
    have hpolP : LaurentSeriesAtDisc.HasPolarOrderLe C.toLr j (∏ s', C.pt (jj s') (yy s') ^ m s') (∑ s', m s' * (if jj s' = j then 1 else 0)) :=
      DiscPolarProducts.hasPolarOrderLe_prod C.toLr j Finset.univ _ _ (fun s' => DiscPolarProducts.hasPolarOrderLe_pow C.toLr j (hpt s') (m s'))
    have hpolM : LaurentSeriesAtDisc.HasPolarOrderLe C.toLr j x0 (∑ s', m s' * (if jj s' = j then 1 else 0)) := by
      rw [hx0e]; simpa using LaurentSeriesAtDisc.hasPolarOrderLe_mul C.toLr j hpolP hpolv
    have hlamM : LaurentSeriesAtDisc.Lam C.toLr j (∑ s', m s' * (if jj s' = j then 1 else 0)) x0 =
        (∏ s', (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s') * LaurentSeriesAtDisc.Lam C.toLr j 0 v := by
      have e1 := LaurentSeriesAtDisc.lam_mul C.toLr j hpolP hpolv
      rw [add_zero] at e1
      rw [hx0e, e1, DiscPolarProducts.lam_prod C.toLr j Finset.univ _ _ (fun s' => DiscPolarProducts.hasPolarOrderLe_pow C.toLr j (hpt s') (m s'))]
      congr 1
      refine Finset.prod_congr rfl fun s' _ => ?_
      rw [DiscPolarProducts.lam_pow C.toLr j (hpt s'), hlampt]
    rw [← hlamN, LaurentSeriesAtDisc.lam_shift C.toLr j hpolN hpolM, hlamM]
  have hU := disc_uniformiser_of hC l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hval
  have hO := order_of_series_dvd_of hC l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q
  have hvbd : ∀ j : Fin (r + 1), BoundedSeriesCancellation.Bd (LaurentSeriesAtDisc.Lam C.toLr j 0 v) := by
    intro j
    refine ⟨‖v‖, fun n => ?_⟩
    simp only [LaurentSeriesAtDisc.Lam, PowerSeries.coeff_mk]
    exact (C.nr v ‖v‖ (norm_nonneg _)).1 le_rfl j _
  have hfacbd : ∀ (j : Fin (r + 1)) (T : Finset ι), BoundedSeriesCancellation.Bd (∏ s' ∈ T, (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s') := by
    intro j T
    induction T using Finset.induction_on with
    | empty => simpa using DiscPolarProducts.bd_X_pow (B := B) 0
    | insert e T he ih =>
      rw [Finset.prod_insert he]
      refine BoundedSeriesCancellation.Bd_mul (BoundedSeriesCancellation.Bd_pow ?_ _) ih
      split_ifs
      · exact BoundedSeriesCancellation.Bd_lin _
      · simpa using DiscPolarProducts.bd_X_pow (B := B) 0
  have hvta : ∀ (j : Fin (r + 1)) (z : B), ‖z‖ < 1 →
      Val (Q j z) (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j))) z := by
    intro j z hz
    have hco : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
    have hV : X.ta j ∈ M.V (X.w j).1 := (((X.xp.2.2 (X.ta j)).2.2.2 j).1).2 fun n => by
      rw [hco]; by_cases hn : n = 1
      · subst hn; simp
      · rw [Pi.single_eq_of_ne hn]; simp
    have hneg : ∀ n < (0 : ℤ), ‖S.C.co (X.ex (X.ta j)) j n‖ < 1 := fun n hn => by
      rw [hco, Pi.single_eq_of_ne (by omega)]; simp
    have hv := hval j z hz (X.ta j) hV hneg
    have hs : (∑' n : ℕ, rd (S.C.co (X.ex (X.ta j)) j n) * z ^ n) = z := by
      rw [tsum_eq_single 1 (fun n hn => by
        rw [hco, Pi.single_eq_of_ne (by exact_mod_cast hn), UnitCoefficientShift.reduction_zero₆ b h1, zero_mul])]
      rw [hco]; simp [UnitCoefficientShift.reduction_one₅ b h1]
    rwa [hs] at hv
  have hordZ : ∀ (j : Fin (r + 1)) (z : B), ‖z‖ < 1 → z ≠ 0 →
      (Q j z).1.valuation (f0 (X.w j).1) ≤ (Q j z).1.valuation
        (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z) ^
          (∑ s ∈ Finset.univ.filter (fun s => jj s = j ∧ yy s = z), m s) := by
    intro j z hz hz0
    obtain ⟨N, h, s, hA, hhO, hfh, hXX⟩ := hser j
    have hsplit : (∏ s', (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s') =
        BoundedSeriesCancellation.lin z ^ (∑ s ∈ Finset.univ.filter (fun s => jj s = j ∧ yy s = z), m s) *
          ∏ s' ∈ Finset.univ.filter (fun s => ¬ (jj s = j ∧ yy s = z)), (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s' := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => jj s = j ∧ yy s = z), ← Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.prod_congr rfl fun s' hs' => ?_
      rw [Finset.mem_filter] at hs'
      rw [if_pos hs'.2.1, hs'.2.2]
    have hD1 : BoundedSeriesCancellation.DivisibleByLinearPower z (∑ s ∈ Finset.univ.filter (fun s => jj s = j ∧ yy s = z), m s)
        (PowerSeries.X ^ (∑ s', m s' * (if jj s' = j then 1 else 0)) * s h) := by
      refine ⟨PowerSeries.X ^ N * ((∏ s' ∈ Finset.univ.filter (fun s => ¬ (jj s = j ∧ yy s = z)),
        (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s') * LaurentSeriesAtDisc.Lam C.toLr j 0 v), ?_, ?_⟩
      · exact BoundedSeriesCancellation.Bd_mul (DiscPolarProducts.bd_X_pow N) (BoundedSeriesCancellation.Bd_mul (hfacbd j _) (hvbd j))
      · rw [hXX, hsplit]; ring
    have hbdsh : BoundedSeriesCancellation.Bd (s h) := hA.2.2.2.2.2.1 h hhO
    have hev : BoundedSeriesCancellation.ev z (PowerSeries.X ^ (∑ s', m s' * (if jj s' = j then 1 else 0))) ≠ 0 := by
      rw [DiscPolarProducts.ev_X_pow]; exact pow_ne_zero _ hz0
    obtain ⟨g, hg, hgs⟩ := BoundedSeriesCancellation.dz_of_dz_mul_of_ev_ne_zero hz hbdsh (DiscPolarProducts.bd_X_pow _) hev _ hD1
    have hvh := hO j s hA (hU j) h hhO z hz _ (fun n => PowerSeries.coeff n g) hg (by rw [hgs]; congr 1; ext n; simp)
    have hv1 : (Q j z).1.valuation (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j))) = 1 :=
      valuation_eq_one_of_val (Q j z) (hvta j z hz) hz0
    rw [← hfh, map_mul, map_pow, hv1, one_pow, one_mul] at hvh
    exact hvh
  have hord0 : ∀ j : Fin (r + 1),
      (Q j 0).1.valuation (f0 (X.w j).1) ≤ (Q j 0).1.valuation
        (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j))) ^
          (((∑ s ∈ Finset.univ.filter (fun s => jj s = j ∧ yy s = 0), m s : ℕ) : ℤ) -
            ((∑ s ∈ Finset.univ.filter (fun s => jj s = j), m s : ℕ) : ℤ)) := by
    intro j
    obtain ⟨N, h, s, hA, hhO, hfh, hXX⟩ := hser j
    have hMj : ∑ s', m s' * (if jj s' = j then 1 else 0) = ∑ s ∈ Finset.univ.filter (fun s => jj s = j), m s := by
      rw [Finset.sum_filter]; simp [mul_ite]
    rw [hMj] at hXX
    set Mj := ∑ s ∈ Finset.univ.filter (fun s => jj s = j), m s with hMjdef
    set m0 := ∑ s ∈ Finset.univ.filter (fun s => jj s = j ∧ yy s = 0), m s with hyp442
    set Ψ0 := (∏ s' ∈ Finset.univ.filter (fun s => ¬ (jj s = j ∧ yy s = 0)),
      (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s') * LaurentSeriesAtDisc.Lam C.toLr j 0 v with hΨ0
    have hlin0 : BoundedSeriesCancellation.lin (0 : B) = PowerSeries.X := by rw [DiscPolarProducts.lin_eq, map_zero, sub_zero]
    have hsplit : (∏ s', (if jj s' = j then BoundedSeriesCancellation.lin (yy s') else 1) ^ m s') * LaurentSeriesAtDisc.Lam C.toLr j 0 v =
        PowerSeries.X ^ m0 * Ψ0 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => jj s = j ∧ yy s = 0), hΨ0, ← mul_assoc]
      congr 1
      rw [hyp442, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.prod_congr rfl fun s' hs' => ?_
      rw [Finset.mem_filter] at hs'
      rw [if_pos hs'.2.1, hs'.2.2, hlin0]
    have hbdΨ : BoundedSeriesCancellation.Bd Ψ0 := BoundedSeriesCancellation.Bd_mul (hfacbd j _) (hvbd j)
    have hcc : PowerSeries.constantCoeff Ψ0 ≠ 0 := by
      rw [hΨ0, map_mul, map_prod]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s' hs' => ?_) ?_
      · rw [Finset.mem_filter] at hs'
        rw [map_pow]
        refine pow_ne_zero _ ?_
        split_ifs with hj
        · rw [DiscPolarProducts.lin_eq, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub, neg_ne_zero]
          exact fun h0 => hs'.2 ⟨hj, h0⟩
        · simp
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp only [LaurentSeriesAtDisc.Lam, PowerSeries.coeff_mk, Nat.cast_zero, sub_zero]
        intro h0
        have hn := (C.nr (v - 1) ‖v - 1‖ (norm_nonneg _)).1 le_rfl j 0
        rw [map_sub, Pi.sub_apply, Pi.sub_apply, UnitCoefficientShift.co_one, if_pos rfl] at hn
        have h0' : C.co v j 0 = 0 := h0
        rw [h0', zero_sub, norm_neg] at hn
        have h1' : ‖(1 : B)‖ < 1 := lt_of_le_of_lt (hn.trans hv1) hu'
        simp at h1'
    have hXX2 : PowerSeries.X ^ Mj * s h = PowerSeries.X ^ (N + m0) * Ψ0 := by
      rw [hXX, hsplit, pow_add, mul_assoc]
    have hXne : ∀ k : ℕ, (PowerSeries.X ^ k : PowerSeries B) ≠ 0 := fun k => pow_ne_zero _ PowerSeries.X_ne_zero
    have hle : Mj ≤ N + m0 := by
      by_contra hlt
      rw [not_le] at hlt
      have e : PowerSeries.X ^ (N + m0) * (PowerSeries.X ^ (Mj - (N + m0)) * s h) = PowerSeries.X ^ (N + m0) * Ψ0 := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, hXX2]
      have e2 := mul_left_cancel₀ (hXne _) e
      apply hcc
      rw [← e2, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
    have hsh : s h = PowerSeries.X ^ (N + m0 - Mj) * Ψ0 := by
      apply mul_left_cancel₀ (hXne Mj)
      rw [hXX2]
      rw [show PowerSeries.X ^ Mj * (PowerSeries.X ^ (N + m0 - Mj) * Ψ0) = PowerSeries.X ^ (N + m0) * Ψ0 by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]]
    have hvh := hO j s hA (hU j) h hhO 0 (by simp) (N + m0 - Mj) (fun n => PowerSeries.coeff n Ψ0) hbdΨ
      (by rw [hsh, map_zero, sub_zero]; congr 1; ext n; simp)
    rw [map_zero, sub_zero] at hvh
    set x := (Q j 0).1.valuation (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)))
    have hu0 := (hU j 0 (by simp)).1
    have hx0 : x ≠ 0 := by
      intro h0
      have hne : M.red (X.w j).1 (X.ta j) ≠ 0 := fun h0 => Voc_unif_ne_zero (X.w j).2 (X.pl.2.2.2.2 j).2.2.1 (by rw [h0, map_zero])
      exact hne ((map_eq_zero _).1 ((Valuation.zero_iff _).1 h0))
    rw [← hfh, map_mul, map_pow] at hvh
    have h3 := mul_le_mul_of_nonneg_left hvh (zero_le (a := x ^ (-(N : ℤ))))
    rw [← zpow_natCast x N, ← mul_assoc, ← zpow_add₀ hx0, neg_add_cancel, zpow_zero, one_mul, ← zpow_natCast, ← zpow_add₀ hx0] at h3
    convert h3 using 2
    push_cast [Nat.cast_sub hle]
    ring
  have castQ : ∀ {a' b' : Fin (r + 1)} (hab : a' = b') (h : (X.w a').1 = (X.w b').1) (z : B),
      (h ▸ Q a' z : HPlace B (L (X.w b').1)) = Q b' z := by
    intro a' b' hab h z; subst hab; rfl
  have hDexp : ∀ i' (W' : HPlace B (L i')), DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) i' W' =
      ∑ s, (m s : ℤ) * ((Pi.single (X.w (jj s)).1 (Finsupp.single (Q (jj s) (yy s)) 1 - Finsupp.single (Q (jj s) 0) 1) :
        ∀ i, HDiv B (L i)) i') W' := by
    intro i' W'
    simp only [DiscPointDivisor₂, Finset.sum_apply, Pi.smul_apply, Finsupp.coe_finsetSum, Finsupp.smul_apply, smul_eq_mul]
  have huv : ∀ {i' : Fin M.n} {W1 : HPlace B (L i')} {t1 : L i'} (π1 : L i'), IsUnif W1 t1 → IsUnif W1 π1 →
      W1.1.valuation π1 = W1.1.valuation t1 := fun π1 h1 h2 => le_antisymm (h1.2 _ h2.1) (h2.2 _ h1.1)
  have hDD := hD l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hval
  by_cases hZ : ∃ s0, ∃ h0 : (X.w (jj s0)).1 = i, yy s0 ≠ 0 ∧ (h0 ▸ Q (jj s0) (yy s0) : HPlace B (L i)) = W
  · obtain ⟨s0, h0, hz0, hW⟩ := hZ
    subst h0
    have hW' : W = Q (jj s0) (yy s0) := hW.symm
    subst hW'
    have hc : ∀ s, ((Pi.single (X.w (jj s)).1 (Finsupp.single (Q (jj s) (yy s)) 1 - Finsupp.single (Q (jj s) 0) 1) :
        ∀ i, HDiv B (L i)) (X.w (jj s0)).1) (Q (jj s0) (yy s0)) = if jj s = jj s0 ∧ yy s = yy s0 then 1 else 0 := by
      intro s
      rw [DiscPolarProducts.pi_single_place_difference_apply]
      by_cases hs : (X.w (jj s)).1 = (X.w (jj s0)).1
      · rw [dif_pos hs]
        have e1 : (hs ▸ Q (jj s) (yy s) : HPlace B (L (X.w (jj s0)).1)) = Q (jj s0) (yy s0) ↔ (jj s = jj s0 ∧ yy s = yy s0) :=
          ⟨fun he => hDD (jj s) (jj s0) (yy s) (yy s0) (hy s) (hy s0) hs he, fun ⟨e1, e2⟩ => by rw [← e2]; exact castQ e1 hs _⟩
        have e2 : ¬ ((hs ▸ Q (jj s) 0 : HPlace B (L (X.w (jj s0)).1)) = Q (jj s0) (yy s0)) := fun he =>
          hz0 ((hDD (jj s) (jj s0) 0 (yy s0) (by simp) (hy s0) hs he).2.symm)
        rw [if_neg e2, sub_zero]
        by_cases hp : jj s = jj s0 ∧ yy s = yy s0
        · rw [if_pos (e1.2 hp), if_pos hp]
        · rw [if_neg (mt e1.1 hp), if_neg hp]
      · rw [dif_neg hs, if_neg (fun hp => hs (by rw [hp.1]))]
    have hDv : DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) (X.w (jj s0)).1 (Q (jj s0) (yy s0)) =
        ((∑ s ∈ Finset.univ.filter (fun s => jj s = jj s0 ∧ yy s = yy s0), m s : ℕ) : ℤ) := by
      rw [hDexp]
      simp only [hc, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]; push_cast; rfl
    have h1' := hordZ (jj s0) (yy s0) (hy s0) hz0
    rw [huv _ ht (hU _ _ (hy s0))] at h1'
    rw [hDv, zpow_natCast]
    exact h1'
  · by_cases hC0 : ∃ j, ∃ h0 : (X.w j).1 = i, (h0 ▸ Q j 0 : HPlace B (L i)) = W
    · obtain ⟨j, h0, hW⟩ := hC0
      subst h0
      have hW' : W = Q j 0 := hW.symm
      subst hW'
      have hc : ∀ s, ((Pi.single (X.w (jj s)).1 (Finsupp.single (Q (jj s) (yy s)) 1 - Finsupp.single (Q (jj s) 0) 1) :
          ∀ i, HDiv B (L i)) (X.w j).1) (Q j 0) = (if jj s = j ∧ yy s = 0 then 1 else 0) - (if jj s = j then 1 else 0) := by
        intro s
        rw [DiscPolarProducts.pi_single_place_difference_apply]
        by_cases hs : (X.w (jj s)).1 = (X.w j).1
        · rw [dif_pos hs]
          have e1 : (hs ▸ Q (jj s) (yy s) : HPlace B (L (X.w j).1)) = Q j 0 ↔ (jj s = j ∧ yy s = 0) :=
            ⟨fun he => hDD (jj s) j (yy s) 0 (hy s) (by simp) hs he, fun ⟨e1, e2⟩ => by rw [← e2]; exact castQ e1 hs _⟩
          have e2 : (hs ▸ Q (jj s) 0 : HPlace B (L (X.w j).1)) = Q j 0 ↔ jj s = j :=
            ⟨fun he => (hDD (jj s) j 0 0 (by simp) (by simp) hs he).1, fun e => castQ e hs _⟩
          by_cases hp : jj s = j ∧ yy s = 0
          · rw [if_pos (e1.2 hp), if_pos hp, if_pos (e2.2 hp.1), if_pos hp.1]
          · rw [if_neg (mt e1.1 hp), if_neg hp]
            by_cases hq : jj s = j
            · rw [if_pos (e2.2 hq), if_pos hq]
            · rw [if_neg (mt e2.1 hq), if_neg hq]
        · rw [dif_neg hs, if_neg (fun hp => hs (by rw [hp.1])), if_neg (fun hp => hs (by rw [hp])), sub_zero]
      have hDv : DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) (X.w j).1 (Q j 0) =
          ((∑ s ∈ Finset.univ.filter (fun s => jj s = j ∧ yy s = 0), m s : ℕ) : ℤ) -
            ((∑ s ∈ Finset.univ.filter (fun s => jj s = j), m s : ℕ) : ℤ) := by
        rw [hDexp]
        simp only [hc, mul_sub, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]; push_cast; rfl
      have h1' := hord0 j
      have hU0 := hU j 0 (by simp)
      rw [map_zero, sub_zero] at hU0
      rw [huv _ ht hU0] at h1'
      rw [hDv]
      exact h1'
    · have hc : ∀ s, ((Pi.single (X.w (jj s)).1 (Finsupp.single (Q (jj s) (yy s)) 1 - Finsupp.single (Q (jj s) 0) 1) :
          ∀ i, HDiv B (L i)) i) W = 0 := by
        intro s
        rw [DiscPolarProducts.pi_single_place_difference_apply]
        by_cases hs : (X.w (jj s)).1 = i
        · rw [dif_pos hs]
          have e2 : ¬ ((hs ▸ Q (jj s) 0 : HPlace B (L i)) = W) := fun he => hC0 ⟨jj s, hs, he⟩
          have e1 : ¬ ((hs ▸ Q (jj s) (yy s) : HPlace B (L i)) = W) := by
            intro he
            by_cases hy0 : yy s = 0
            · rw [hy0] at he; exact e2 he
            · exact hZ ⟨s, hs, hy0, he⟩
          rw [if_neg e1, if_neg e2, sub_zero]
        · rw [dif_neg hs]
      have hD0 : DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) i W = 0 := by
        rw [hDexp]; simp [hc]
      have hmem : f0 i ∈ W.1 := by
        refine hreg i W fun w' hcw j hjw => ?_
        have hj : (X.w j).1 = i := congrArg Sigma.fst hjw
        subst hj
        have hw' : (X.w j).2 = w' := eq_of_heq (Sigma.ext_iff.1 hjw).2
        have hWQ := hQ0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hval j W (by rw [hcw, ← hw'])
        exact hC0 ⟨j, rfl, hWQ.symm⟩
      rw [hD0, zpow_zero]
      exact (W.1.valuation_le_one_iff _).2 hmem
end PadicSections.G.LocalCurveModels
