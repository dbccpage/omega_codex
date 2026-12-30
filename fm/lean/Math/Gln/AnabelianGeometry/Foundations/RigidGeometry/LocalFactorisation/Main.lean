import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.Lemmas
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem singleDiscFactorisation_of_vanishingOrderDivisibility (hLoc : LocalSeriesLemmaMu) (hSd : VanishingOrderDivisibility) (hSp : DiscPointsDistinctPlaces) : SingleDiscFactorisation := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U ι _ jj yy e g x hy hSr hdv j
  obtain ⟨N, q, cs, xs, hxs, hrep, hco⟩ := hSr j
  obtain ⟨s, hs1, hs2, hs3, hs4, hs5, -, hs7, -, hs9, -⟩ := hLoc l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j
  obtain ⟨hhO, -⟩ := series_sum_smul_red_eq U j hs1 (fun h hh h' hh' => (hs3 h hh h' hh').2.1) hs4 cs xs hxs
  set T := algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j)) with hT
  set h := ∑ e, cs e • algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (xs e)) with hh
  set Jf := Finset.univ.filter (fun s => jj s = j) with hJf
  set E0 := ∑ s ∈ Jf.filter (fun s => yy s = 0), e s with hE0
  set m' := ∑ s ∈ Jf.filter (fun s => ¬ yy s = 0), e s with hm'
  have hm : ∑ s ∈ Jf, e s = E0 + m' := (Finset.sum_filter_add_sum_filter_not Jf (fun s => yy s = 0) e).symm
  have hD : ∀ z, ‖z‖ < 1 → DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) (X.w j).1 (U.Q j z) =
      ∑ t, (e t : ℤ) * (if jj t = j ∧ yy t = z then 1 else 0) - ∑ t, (e t : ℤ) * (if jj t = j ∧ (0 : B) = z then 1 else 0) := by
    intro z hz
    unfold DiscPointDivisor₃
    rw [Finset.sum_apply, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, Finsupp.smul_apply, Pi.single_sub, Pi.sub_apply, Finsupp.sub_apply,
      hSp l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j (jj t) z (yy t) hz (hy t),
      hSp l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j (jj t) z 0 hz (by simp), smul_eq_mul, mul_sub]
  have hvh : ∀ z, ‖z‖ < 1 → (U.Q j z).1.valuation h = (U.Q j z).1.valuation T ^ N *
      (U.Q j z).1.valuation (T - algebraMap B _ z) ^ (DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) (X.w j).1 (U.Q j z)) := by
    intro z hz
    rw [← hrep, map_mul, map_pow, (hdv (X.w j).1).2 _ _ (hs9 z hz)]
  have hzne : ∀ z, ‖z‖ < 1 → z ≠ 0 → (U.Q j z).1.valuation h =
      (U.Q j z).1.valuation (T - algebraMap B _ z) ^ (∑ s ∈ Jf.filter (fun s => yy s = z), e s) := by
    intro z hz hz0
    have hc := place_valuation_algebraMap_eq_one₂ (U.Q j z) hz0
    have hvT : (U.Q j z).1.valuation T = 1 := by
      have e1 : T = (T - algebraMap B _ z) + algebraMap B _ z := by ring
      rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact (hs9 z hz).1), hc]
    have hex : DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) (X.w j).1 (U.Q j z) = ((∑ s ∈ Jf.filter (fun s => yy s = z), e s : ℕ) : ℤ) := by
      rw [hD z hz]
      simp only [mul_ite, mul_one, mul_zero]
      have h2 : (∑ t, if jj t = j ∧ (0 : B) = z then (e t : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ => if_neg fun ht => hz0 ht.2.symm
      rw [h2, sub_zero]
      push_cast
      rw [hJf, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : jj t = j <;> by_cases h2 : yy t = z <;> simp [h1, h2]
    rw [hvh z hz, hvT, one_pow, one_mul, hex, zpow_natCast]
  have hz00 : ‖(0 : B)‖ < 1 := by rw [norm_zero]; exact zero_lt_one
  have hT0 : T - algebraMap B (U.L (X.w j).1) 0 = T := by rw [map_zero, sub_zero]
  have eq_zero_of_refineMap_eq_zero_of_cocycle : DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) (X.w j).1 (U.Q j 0) = -((m' : ℕ) : ℤ) := by
    rw [hD 0 hz00]
    simp only [mul_ite, mul_one, mul_zero, and_true]
    have h3 : (∑ t, if jj t = j then (e t : ℤ) else 0) = ((∑ s ∈ Jf, e s : ℕ) : ℤ) := by
      rw [hJf]; push_cast; rw [Finset.sum_filter]
    have h4 : (∑ t, if jj t = j ∧ yy t = 0 then (e t : ℤ) else 0) = ((E0 : ℕ) : ℤ) := by
      rw [hE0, hJf]; push_cast; rw [Finset.sum_filter, Finset.sum_filter]
      try exact Finset.sum_congr rfl fun t _ => by by_cases h1 : jj t = j <;> by_cases h2 : yy t = 0 <;> simp [h1, h2]
    rw [h3, h4, hm]; push_cast; ring
  have hv0 : (U.Q j 0).1.valuation h = (U.Q j 0).1.valuation T ^ N * (U.Q j 0).1.valuation T ^ (-((m' : ℕ) : ℤ)) := by
    rw [hvh 0 hz00, hT0, eq_zero_of_refineMap_eq_zero_of_cocycle]
  have hOfReal_T_ne_zero : (U.Q j 0).1.valuation T ≠ 0 := by have := Voc_unif_ne_zero _ (hs9 0 hz00); rwa [hT0] at this
  have hTlt : (U.Q j 0).1.valuation T < 1 := by have := (hs9 0 hz00).1; rwa [hT0] at this
  have hle1 : (U.Q j 0).1.valuation h ≤ 1 := valuation_le_one_of_val _ (hs7 h hhO 0 hz00)
  have hpow : ∀ k : ℕ, 0 < k → (U.Q j 0).1.valuation T ^ k < 1 := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    calc (U.Q j 0).1.valuation T ^ k' * (U.Q j 0).1.valuation T ≤ 1 * (U.Q j 0).1.valuation T :=
          by gcongr; exact pow_le_one' hTlt.le k'
      _ = (U.Q j 0).1.valuation T := one_mul _
      _ < 1 := hTlt
  have hmN : m' ≤ N := by
    by_contra hlt
    rw [not_le] at hlt
    have e1 : (U.Q j 0).1.valuation h * (U.Q j 0).1.valuation T ^ m' = (U.Q j 0).1.valuation T ^ N := by
      rw [hv0, mul_assoc, ← zpow_natCast ((U.Q j 0).1.valuation T) m', ← zpow_add₀ hOfReal_T_ne_zero, neg_add_cancel, zpow_zero, mul_one]
    have e2 : (U.Q j 0).1.valuation T ^ m' = (U.Q j 0).1.valuation T ^ (m' - N) * (U.Q j 0).1.valuation T ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have hTN : (U.Q j 0).1.valuation T ^ N ≠ 0 := pow_ne_zero _ hOfReal_T_ne_zero
    have hc : (U.Q j 0).1.valuation T ^ N < (U.Q j 0).1.valuation T ^ N := by
      calc (U.Q j 0).1.valuation T ^ N = (U.Q j 0).1.valuation h * (U.Q j 0).1.valuation T ^ m' := e1.symm
        _ ≤ 1 * (U.Q j 0).1.valuation T ^ m' := by gcongr
        _ = (U.Q j 0).1.valuation T ^ (m' - N) * (U.Q j 0).1.valuation T ^ N := by rw [one_mul, e2]
        _ < 1 * (U.Q j 0).1.valuation T ^ N := mul_lt_mul_of_pos_right (hpow _ (by omega)) (zero_lt_iff.2 hTN)
        _ = (U.Q j 0).1.valuation T ^ N := one_mul _
    exact lt_irrefl _ hc
  have hvh0 : (U.Q j 0).1.valuation h = (U.Q j 0).1.valuation T ^ (N - m') := by
    have e3 : (U.Q j 0).1.valuation T ^ N = (U.Q j 0).1.valuation T ^ (N - m') * (U.Q j 0).1.valuation T ^ m' := by
      rw [← pow_add, Nat.sub_add_cancel hmN]
    rw [hv0, e3, mul_assoc, ← zpow_natCast ((U.Q j 0).1.valuation T) m', ← zpow_add₀ hOfReal_T_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  set S' := (Jf.image yy).erase 0 with hS'
  have h0S : (0 : B) ∉ S' := Finset.notMem_erase 0 _
  set kk : B → ℕ := fun z => if z = 0 then N - m' else ∑ s ∈ Jf.filter (fun s => yy s = z), e s with hkk
  have hZ : ∀ z ∈ insert (0 : B) S', ‖z‖ < 1 ∧
      (U.Q j z).1.valuation h ≤ (U.Q j z).1.valuation (T - algebraMap B (U.L (X.w j).1) z) ^ kk z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz'
    · refine ⟨hz00, ?_⟩
      rw [hT0, hvh0, show kk 0 = N - m' from if_pos rfl]
    · have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz'
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hz')
      refine ⟨hy t, ?_⟩
      rw [hzne _ (hy t) hz0, show kk (yy t) = ∑ s ∈ Jf.filter (fun s => yy s = yy t), e s from if_neg hz0]
  obtain ⟨ψ, hψb, hφ⟩ := hSd l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j q cs xs (insert 0 S') kk hxs hZ
  set Rr := ∏ z ∈ S', (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ (∑ s ∈ Jf.filter (fun s => yy s = z), e s) with hRr
  have hZp : ∏ z ∈ insert (0 : B) S', (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ kk z = PowerSeries.X ^ (N - m') * Rr := by
    rw [Finset.prod_insert h0S, map_zero, sub_zero, show kk 0 = N - m' from if_pos rfl, hRr]
    congr 1
    exact Finset.prod_congr rfl fun z hz => by rw [show kk z = ∑ s ∈ Jf.filter (fun s => yy s = z), e s from if_neg (Finset.ne_of_mem_erase hz)]
  refine ⟨ψ, hψb, fun n => ?_⟩
  rw [hco n, hφ, hZp, prod_X_sub_pow_eq_prod_fiberwise, ← hE0, ← hS', ← hRr, mul_assoc, mul_assoc]
  have e1 := coeff_X_pow_mul_shift (Rr * ψ) m' (N - m') n
  rw [show m' + (N - m') = N by omega] at e1
  have e2 := coeff_X_pow_mul_shift (Rr * ψ) m' E0 n
  rw [show m' + E0 = ∑ s ∈ Jf, e s by omega] at e2
  rw [e1, e2]
end PadicSections.G.LocalCurveModels
