import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.SeriesOfParameter
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem discSeriesAlgebra_of_local (hLoc : LocalSeriesLemmaMu) : DiscSeriesAlgebra := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U
  have loc := fun j => hLoc l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j
  refine ⟨fun j => ?_, fun x x' g g' h1 h2 j => ?_, fun x x' g h1 h2 => ?_⟩
  · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, -, -, -, -, -⟩ := loc j
    obtain ⟨q, cs, xs, hxs, hrep⟩ := exists_eq_sum_smul_red_discRegular U j hs2
    obtain ⟨-, hsum⟩ := series_sum_smul_red_eq U j hs1 (fun h hh h' hh' => (hs3 h hh h' hh').2.1) hs4 cs xs hxs
    refine ⟨0, q, cs, xs, hxs, by rw [pow_zero, one_mul]; exact hrep, fun n => ?_⟩
    rw [← hsum, ← hrep, hs5, show (1 : U.K) = U.C.c 1 from (map_one _).symm, U.C.cs, PowerSeries.coeff_one]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [if_neg (by omega), if_pos (by omega)]
    · subst hn; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, -, -, -, -, -⟩ := loc j
    have hadd := fun h hh h' hh' => (hs3 h hh h' hh').2.1
    obtain ⟨N, q, cs, xs, hxs, hrep, hco⟩ := h1 j
    obtain ⟨N', q', cs', xs', hxs', hrep', hco'⟩ := h2 j
    obtain ⟨hm, hsum⟩ := series_sum_smul_red_eq U j hs1 hadd hs4 cs xs hxs
    obtain ⟨hm', hsum'⟩ := series_sum_smul_red_eq U j hs1 hadd hs4 cs' xs' hxs'
    set T := algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j)) with hT
    have hprod : T ^ (N + N') * (g * g') (X.w j).1 = (T ^ N * g (X.w j).1) * (T ^ N' * g' (X.w j).1) := by
      rw [Pi.mul_apply, pow_add]; ring
    have hpm : T ^ (N + N') * (g * g') (X.w j).1 ∈ DiscRegularSpan X B U.L j := by
      rw [hprod, hrep, hrep']; exact (hs3 _ hm _ hm').1
    obtain ⟨q'', cs'', xs'', hxs'', hrep''⟩ := exists_eq_sum_smul_red_discRegular U j hpm
    obtain ⟨-, hsum''⟩ := series_sum_smul_red_eq U j hs1 hadd hs4 cs'' xs'' hxs''
    refine ⟨N + N', q'', cs'', xs'', hxs'', hrep'', fun n => ?_⟩
    have hφ : ∑ e, cs'' e • DiscPowerSeries X U.rd j (xs'' e) = (∑ e, cs e • DiscPowerSeries X U.rd j (xs e)) * ∑ e, cs' e • DiscPowerSeries X U.rd j (xs' e) := by
      rw [← hsum'', ← hrep'', hprod, hrep, hrep', (hs3 _ hm _ hm').2.2, hsum, hsum']
    rw [hφ]
    have hmu := U.C.mu x x' j n
    have hf : (fun i => U.C.co x j i * U.C.co x' j (n - i)) = fun i =>
        (if i + (N : ℤ) < 0 then 0 else PowerSeries.coeff (i + N).toNat (∑ e, cs e • DiscPowerSeries X U.rd j (xs e))) *
        (if n - i + (N' : ℤ) < 0 then 0 else PowerSeries.coeff (n - i + N').toNat (∑ e, cs' e • DiscPowerSeries X U.rd j (xs' e))) :=
      funext fun i => by rw [hco i, hco' (n - i)]
    rw [hf] at hmu
    exact hmu.unique (hasSum_shifted_coeff_mul _ _ N N' n)
  · refine boundedLaurentRing_ext₂ U.C.toLr fun j n => ?_
    obtain ⟨s, hs1, hs2, hs3, hs4, hs5, -, -, -, -, -⟩ := loc j
    have hadd := fun h hh h' hh' => (hs3 h hh h' hh').2.1
    obtain ⟨N, q, cs, xs, hxs, hrep, hco⟩ := h1 j
    obtain ⟨N', q', cs', xs', hxs', hrep', hco'⟩ := h2 j
    obtain ⟨hm, hsum⟩ := series_sum_smul_red_eq U j hs1 hadd hs4 cs xs hxs
    obtain ⟨hm', hsum'⟩ := series_sum_smul_red_eq U j hs1 hadd hs4 cs' xs' hxs'
    obtain ⟨hta, hser⟩ := parameter_mem_and_discPowerSeries_eq_X U j
    set T := algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j)) with hT
    have hT1 : T ∈ DiscRegularSpan X B U.L j := Submodule.subset_span ⟨X.ta j, hta, rfl⟩
    have hsT : s T = PowerSeries.X := by rw [hT, hs1 _ hta, hser]
    have hpow : ∀ m : ℕ, T ^ m ∈ DiscRegularSpan X B U.L j ∧ s (T ^ m) = PowerSeries.X ^ m := by
      intro m
      induction m with
      | zero => rw [pow_zero, pow_zero]; exact ⟨hs2, hs5⟩
      | succ m ih => rw [pow_succ, pow_succ, (hs3 _ ih.1 _ hT1).2.2, ih.2, hsT]; exact ⟨(hs3 _ ih.1 _ hT1).1, rfl⟩
    have e1 : s (T ^ N' * (T ^ N * g (X.w j).1)) = PowerSeries.X ^ N' * ∑ e, cs e • DiscPowerSeries X U.rd j (xs e) := by
      rw [(hs3 _ (hpow N').1 _ (hrep ▸ hm)).2.2, (hpow N').2, hrep, hsum]
    have e2 : s (T ^ N * (T ^ N' * g (X.w j).1)) = PowerSeries.X ^ N * ∑ e, cs' e • DiscPowerSeries X U.rd j (xs' e) := by
      rw [(hs3 _ (hpow N).1 _ (hrep' ▸ hm')).2.2, (hpow N).2, hrep', hsum']
    have e3 : T ^ N' * (T ^ N * g (X.w j).1) = T ^ N * (T ^ N' * g (X.w j).1) := by ring
    rw [hco n, hco' n, ← coeff_X_pow_mul_shift _ N N' n, ← coeff_X_pow_mul_shift _ N' N n, ← e1, e3, e2, add_comm N' N]
end PadicSections.G.LocalCurveModels
