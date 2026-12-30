import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.SeriesOfCombination
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.RegularityStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.OffCentresStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem finite_polar_part_regular_of (hN : N1) (hR : PolarFunctionsRegular) : FinitePolarPartRegular := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd K _ C h1 h2 Q hval ι _ jj yy m hy x0 hx0 y0 hy0 hu hu' hrel
  obtain ⟨hN1, -, -⟩ := hN K C.toCe
  obtain ⟨v, -, hyv, -, hvB⟩ := hN1 y0 hu'
  have hvB' : v ∈ C.B := hvB hy0
  have hx0e : x0 = (∏ s, C.pt (jj s) (yy s) ^ m s) * v := by rw [hrel, mul_assoc, hyv, mul_one]
  set Nt : ℕ := ∑ s, m s with hNt
  have hpolB : PolarOrderBound.Pol C.toLr v 0 := by
    intro j n hn
    have h := congrFun ((C.ft v).2.1.1 hvB') (j, (-n - 1).toNat)
    simp only [po] at h
    have e : (-((((-n - 1).toNat : ℕ) : ℤ) + 1)) = n := by omega
    rw [e] at h
    exact h
  have hpol0 : PolarOrderBound.Pol C.toLr x0 Nt := by
    rw [hx0e]
    have := PolarOrderBound.pol_mul C.toLr (PolarOrderBound.pol_prod C.toLr Finset.univ _ (fun s => m s * 1)
      (fun s => PolarOrderBound.pol_pow C.toLr (PolarOrderBound.pol_pt C.toLr (jj s) (yy s)) (m s))) hpolB
    simpa [hNt] using this
  set c : B := C.co x0 0 0 with hc
  let S0 : Finset (PolarIndex r) := Finset.univ ×ˢ Finset.range Nt
  have hpo0 : ∀ p ∉ S0, po (C.co x0) p = 0 := by
    intro p hp
    have hp' : Nt ≤ p.2 := by
      by_contra h; apply hp; exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by omega)⟩
    exact hpol0 p.1 _ (by push_cast; omega)
  have hfin : ∀ j n, C.co x0 j n = (if n = 0 then c else 0) + ∑ p ∈ S0, po (C.co x0) p * C.ι (S.D.a p j n) := by
    intro j n
    have hA := ((C.ft x0).1.1 hx0) j n
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (PolarIndex r)) (s := S0)
      (f := fun p => po (C.co x0) p * C.ι (S.D.a p j n)) (fun p hp => by rw [hpo0 p hp, zero_mul])
    have := hA.unique hs
    rw [← this]; ring
  set γ : ℕ := ∑ p' ∈ S.D.Γ, (p'.2 + 1) with hγ
  have hpolA : ∀ p : PolarIndex r, ∀ j n, n < -((p.2 + 1 + γ : ℕ) : ℤ) → S.D.a p j n = 0 := by
    intro p j n hn
    by_cases hpG : p ∈ S.D.Γ
    · rw [(S.D.ec p).1 hpG]; rfl
    · set p' : PolarIndex r := (j, (-n - 1).toNat)
      have hp'G : p' ∉ S.D.Γ := by
        intro h
        have hle : p'.2 + 1 ≤ γ := Finset.single_le_sum (f := fun q : PolarIndex r => q.2 + 1) (fun _ _ => Nat.zero_le _) h
        simp only [p'] at hle
        omega
      have h := (S.D.ec p).2.2.1 p' hp'G hpG
      have hne : p' ≠ p := by
        intro h'
        have : p'.2 = p.2 := by rw [h']
        simp only [p'] at this
        omega
      rw [if_neg hne] at h
      simp only [po, p'] at h
      have e : (-((((-n - 1).toNat : ℕ) : ℤ) + 1)) = n := by omega
      rw [e] at h
      exact h
  set N : ℕ := Nt + γ with hN'
  let fm : ∀ i, L i := fun i => algebraMap B (L i) c + ∑ p ∈ S0, po (C.co x0) p • algebraMap (M.Fb i) (L i) (M.red i (X.fn p))
  let xs : Fin (r + 1) → Option S0 → F := fun j e => Option.elim e (X.ta j ^ N) (fun p => X.ta j ^ N * X.fn p.1)
  let cs : Option S0 → B := fun e => Option.elim e c (fun p => po (C.co x0) p.1)
  have hdisc : ∀ j : Fin (r + 1), (∀ e, xs j e ∈ DiscRegularFunctions X j) ∧
      algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) ^ N * fm (X.w j).1 =
        ∑ e, cs e • algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs j e)) ∧
      (∀ n : ℤ, C.co x0 j n = if n + N < 0 then 0 else PowerSeries.coeff (n + N).toNat (∑ e, cs e • DiscPowerSeries X rd j (xs j e))) := by
    intro j
    have hVb : ∀ y ∈ M.V (X.w j).1, ∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1 := fun y hy n => ((X.xp.2.2 y).2.2.2 j).1.1 hy n
    have hVi : ∀ y, (∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1) → y ∈ M.V (X.w j).1 := fun y hy => ((X.xp.2.2 y).2.2.2 j).1.2 hy
    have reduction_mul₂ : ∀ y ∈ M.V (X.w j).1, ∀ y' ∈ M.V (X.w j).1, M.red (X.w j).1 (y * y') = M.red (X.w j).1 y * M.red (X.w j).1 y' :=
      fun y hy y' hy' => by
        unfold GaussModel.red; rw [dif_pos hy, dif_pos hy', dif_pos ((M.V (X.w j).1).mul_mem _ _ hy hy'), ← map_mul]; rfl
    have redone : M.red (X.w j).1 1 = 1 := by unfold GaussModel.red; rw [dif_pos (M.V (X.w j).1).one_mem]; exact map_one _
    have hta : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
    have htaV : X.ta j ∈ M.V (X.w j).1 := hVi _ fun m' => by
      rw [hta, Pi.single_apply]; split_ifs <;> simp
    have hshift : ∀ (y : F) (n' : ℕ) (m' : ℤ), S.C.co (X.ex (X.ta j ^ n' * y)) j m' = S.C.co (X.ex y) j (m' - n') := by
      intro y n' m'; rw [mul_comm, map_mul, map_pow]; exact coeff_mul_parameter_pow S.C.toLr j hta _ n' m'
    have hfnco : ∀ p n', S.C.co (X.ex (X.fn p)) j n' = ((S.D.a p j n' : IntegerSubring₃ k) : ℂ_[l]) := fun p n' => by
      have := congrFun (congrFun (X.xp.2.1 p) j) n'
      exact this
    have hfnV : ∀ p, X.fn p ∈ M.V (X.w j).1 := fun p => hVi _ fun n' => by rw [hfnco]; exact (S.D.ec p).2.2.2 j n'
    have hpowV : X.ta j ^ N ∈ M.V (X.w j).1 := (M.V (X.w j).1).pow_mem htaV N
    have hredpow : ∀ n' : ℕ, M.red (X.w j).1 (X.ta j ^ n') = M.red (X.w j).1 (X.ta j) ^ n' := by
      intro n'
      induction n' with
      | zero => simp [redone]
      | succ n' ih => rw [pow_succ, reduction_mul₂ _ ((M.V (X.w j).1).pow_mem htaV n') _ htaV, ih, pow_succ]
    have hco1 : ∀ n', S.C.co (X.ex (X.ta j ^ N)) j n' = if n' - N = 0 then 1 else 0 := by
      intro n'
      have := hshift 1 N n'
      rw [mul_one] at this
      rw [this, map_one, UnitCoefficientShift.co_one]
    refine ⟨fun e => ?_, ?_, fun n => ?_⟩
    · cases e with
      | none =>
        refine ⟨hpowV, fun n' hn' => ?_⟩
        show ‖S.C.co (X.ex (X.ta j ^ N)) j n'‖ < 1
        rw [hco1, if_neg (by omega)]; simp
      | some p =>
        refine ⟨(M.V (X.w j).1).mul_mem _ _ hpowV (hfnV p.1), fun n' hn' => ?_⟩
        show ‖S.C.co (X.ex (X.ta j ^ N * X.fn p.1)) j n'‖ < 1
        have hp2 : p.1.2 < Nt := (Finset.mem_range.1 (Finset.mem_product.1 p.2).2)
        rw [hshift, hfnco, hpolA p.1 j _ (by push_cast; omega)]
        simp
    · simp only [fm, mul_add, Finset.mul_sum, Fintype.sum_option, xs, cs, Option.elim]
      rw [← Finset.sum_coe_sort S0]
      congr 1
      · rw [hredpow, map_pow, Algebra.smul_def, mul_comm]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [reduction_mul₂ _ hpowV _ (hfnV p.1), hredpow, map_mul, map_pow, mul_smul_comm]
    · split_ifs with hn
      · exact hpol0 j n (by push_cast; omega)
      · have hq : (((n + N).toNat : ℕ) : ℤ) = n + N := Int.toNat_of_nonneg (by omega)
        rw [hfin j n, map_sum, Fintype.sum_option, PowerSeries.coeff_smul]
        simp only [PowerSeries.coeff_smul, xs, cs, Option.elim, DiscPowerSeries, PowerSeries.coeff_mk]
        rw [← Finset.sum_coe_sort S0]
        congr 1
        · rw [hco1, hq]
          by_cases h0 : n = 0
          · simp [h0, UnitCoefficientShift.reduction_one₅ b h1]
          · rw [if_neg (show n + (N : ℤ) - N ≠ 0 by omega), if_neg h0, UnitCoefficientShift.reduction_zero₆ b h1, smul_zero]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [hshift, hfnco, hq, show n + (N : ℤ) - N = n by ring, ← h2, smul_eq_mul]
  have hne : ∀ j : Fin (r + 1), fm (X.w j).1 ≠ 0 := by
    intro j hfm
    obtain ⟨hxs, hid, hcoef⟩ := hdisc j
    obtain ⟨s, a1, -, a3, a4, -, -, -, -⟩ := exists_disc_series_map_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hval j
    have hsum0 : ∑ e, cs e • algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs j e)) = 0 := by
      rw [← hid, hfm, mul_zero]
    have hmem : ∀ e, algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs j e)) ∈ DiscRegularSpan X B L j :=
      fun e => Submodule.subset_span ⟨xs j e, hxs e, rfl⟩
    have hs0 : s 0 = 0 := by
      have h := (a3 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)).2.1
      rw [add_zero] at h
      exact left_eq_add.1 h
    have hslin : ∀ T : Finset (Option S0), s (∑ e ∈ T, cs e • algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs j e))) =
        ∑ e ∈ T, cs e • DiscPowerSeries X rd j (xs j e) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using hs0
      | insert e T he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he,
          (a3 _ (Submodule.smul_mem _ _ (hmem e)) _ (Submodule.sum_mem _ fun e' _ => Submodule.smul_mem _ _ (hmem e'))).2.1,
          a4 _ _ (hmem e), a1 _ (hxs e), ih]
    have h0 := hcoef 0
    rw [if_neg (by omega)] at h0
    have hc0 : C.co x0 j 0 = 0 := by
      rw [h0, ← hslin Finset.univ, hsum0, hs0, map_zero]
    have hn := (C.nr (x0 - 1) ‖x0 - 1‖ (norm_nonneg _)).1 le_rfl j 0
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, hc0, UnitCoefficientShift.co_one, if_pos rfl, zero_sub, norm_neg] at hn
    have h1' : ‖(1 : B)‖ < 1 := lt_of_le_of_lt hn hu
    simp at h1'
  refine ⟨fun i => if fm i = 0 then 1 else fm i, finitePolarPart_sr X L rd C x0 _ (fun j => ⟨N, Option S0, inferInstance, cs, xs j, (hdisc j).1,
    by beta_reduce; rw [if_neg (hne j)]; exact (hdisc j).2.1, (hdisc j).2.2⟩), fun i => ?_, fun i W hW => ?_⟩
  · beta_reduce
    split_ifs with h
    · exact one_ne_zero
    · exact h
  · beta_reduce
    split_ifs with h
    · exact W.1.one_mem
    · refine W.1.add_mem _ _ (W.2.1 c) (W.1.toSubring.sum_mem fun p _ => ?_)
      rw [Algebra.smul_def]
      exact W.1.mul_mem _ _ (W.2.1 _) (hR l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hval i W hW p)
end PadicSections.G.LocalCurveModels
