import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticePushforwardStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Cells

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent AbsoluteGrothendieck.SecondMomentDistributions.D
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def natRep (n : ℕ) (a : ℤ_[p]) : ℕ := (PadicInt.toZModPow n a).val + p ^ n

theorem natRep_pos (n : ℕ) (a : ℤ_[p]) : 1 ≤ natRep p n a := by
  unfold natRep
  have := pow_pos (Fact.out : p.Prime).pos n
  omega

theorem natRep_cong (n : ℕ) (a : ℤ_[p]) :
    PadicInt.toZModPow n (natRep p n a : ℤ_[p]) = PadicInt.toZModPow n a := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold natRep
  rw [map_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_pow, ← Nat.cast_pow,
    ZMod.natCast_self, add_zero]

theorem natRep_norm (n : ℕ) (a : ℤ_[p]) :
    ‖(natRep p n a : ℤ_[p]) - a‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
  (ap_eq_iff p n _ a).1 (by unfold ap; rw [natRep_cong])

theorem inv_pow_cong {a : ℂ_[p]} {n N : ℕ} (hn : 1 ≤ n) (ha : a ^ p ^ n = 1)
    (hN : PadicInt.toZModPow n (N : ℤ_[p]) = 1) : a ^ N = a := by
  have hp1 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  rw [map_natCast] at hN
  have hmod : N % p ^ n = 1 := by
    have := (ZMod.natCast_eq_natCast_iff N 1 (p ^ n)).1 (by rw [hN, Nat.cast_one])
    rw [this]; exact Nat.mod_eq_of_lt hp1
  rw [← Nat.div_add_mod N (p ^ n), hmod, pow_add, pow_mul, ha, one_pow, one_mul, pow_one]

section Chr
variable {e : ℚ_[p] → ℂ_[p]} {ι : Type} [Fintype ι]

theorem inv_chr_lev (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (δ : ι → ZMod (p ^ n))
    (χ : LocallyConstant (Lat p ι) ℂ_[p])
    (hχ : ∀ x, χ x = e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n))
    (hχ0 : χ 0 = 1) (hχm : ∀ x y, χ (x + y) = χ x * χ y) (z : Lat p ι)
    (hz : ∀ i, ‖z i‖ ≤ (p : ℝ) ^ (-(n : ℤ))) : χ z = 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hχ]
  apply (he.2 _).2
  rw [Finset.sum_div]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [mul_div_assoc, norm_mul]
  apply mul_le_one₀ (by rw [← PadicInt.coe_natCast]; exact PadicInt.norm_le_one _) (norm_nonneg _)
  rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hpR _)]
  exact hz i

theorem inv_chr_nsmul (χ : LocallyConstant (Lat p ι) ℂ_[p]) (hχ0 : χ 0 = 1)
    (hχm : ∀ x y, χ (x + y) = χ x * χ y) (k : ℕ) (y : Lat p ι) : χ (k • y) = χ y ^ k := by
  induction k with
  | zero => rw [zero_smul, hχ0, pow_zero]
  | succ k ih => rw [succ_nsmul, hχm, ih, pow_succ]

end Chr

theorem inv_T_cont {h' : ℕ} (T : Module.End ℤ_[p] (Lat p (Fin h'))) : Continuous T := by
  have hT : ⇑T = fun y => ∑ j, y j • T (Pi.single j 1) := by
    funext y
    conv_lhs => rw [pi_eq_sum_univ y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : (fun k => if j = k then (1 : ℤ_[p]) else 0) = Pi.single j 1 := by
      funext k; simp [Pi.single_apply, eq_comm]
    rw [map_smul, hs]
  rw [hT]
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

theorem lc_pow_apply {X : Type} [TopologicalSpace X] (f : LocallyConstant X ℂ_[p]) (k : ℕ)
    (x : X) : (f ^ k) x = f x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, LocallyConstant.mul_apply, ih]

theorem inv_cut : InvarianceStep p := by
  intro F _ _ _ φ χE Q W hW h' J hJ i ΦY b hhom hK hJΦ hE hb
  classical
  obtain ⟨e, he⟩ := d_D1_thm (p := p)
  have hTc : Continuous (b • ΦY) := inv_T_cont p (b • ΦY)
  have hcomap : ∀ (χ' : LocallyConstant (Lat p (Fin h')) ℂ_[p]) x,
      (LocallyConstant.comap ⟨b • ΦY, hTc⟩ χ') x = χ' ((b • ΦY) x) := fun χ' x => rfl
  have key : ∀ (n : ℕ), 1 ≤ n → ∀ (δ : Fin h' → ZMod (p ^ n))
      (χ : LocallyConstant (Lat p (Fin h')) ℂ_[p]),
      (∀ x, χ x = e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) /
        (p : ℚ_[p]) ^ n)) → χ 0 = 1 → (∀ x y, χ (x + y) = χ x * χ y) →
      Q (pullbackExtendZero p W hW J hJ (LocallyConstant.comap ⟨b • ΦY, hTc⟩ χ)) =
        Q (pullbackExtendZero p W hW J hJ χ) := by
    intro n hn δ χ hχ hχ0 hχm
    have hψW : ∀ x ∈ W, pullbackExtendZero p W hW J hJ χ x = χ (J x) := fun x hx => by
      rw [pullbackExtendZero_apply, if_pos hx]
    have hψW' : ∀ x ∉ W, pullbackExtendZero p W hW J hJ χ x = 0 := fun x hx => by
      rw [pullbackExtendZero_apply, if_neg hx]
    have hord : ∀ y : Lat p (Fin h'), χ y ^ p ^ n = 1 := by
      intro y
      rw [← inv_chr_nsmul p χ hχ0 hχm]
      apply inv_chr_lev p he n δ χ hχ hχ0 hχm
      intro j
      rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, norm_mul, PadicInt.norm_p_pow]
      exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg _) _) (PadicInt.norm_le_one _)
    set bt := natRep p n b with hbt
    set bE := natRep p n (χE ^ p ^ i) with hbE
    have hbt1 : 1 ≤ bt := natRep_pos p n b
    have hbE1 : 1 ≤ bE := natRep_pos p n _
    have hchi_b : ∀ y, χ (b • y) = χ y ^ bt := by
      intro y
      have hz : χ ((b - (bt : ℤ_[p])) • y) = 1 := by
        apply inv_chr_lev p he n δ χ hχ hχ0 hχm
        intro j
        rw [Pi.smul_apply, smul_eq_mul, norm_mul]
        have : ‖b - (bt : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
          rw [norm_sub_rev]; exact natRep_norm p n b
        exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) this
      have hsplit : b • y = (bt : ℤ_[p]) • y + (b - (bt : ℤ_[p])) • y := by
        rw [← add_smul]; congr 1; ring
      rw [hsplit, hχm, hz, mul_one, Nat.cast_smul_eq_nsmul, inv_chr_nsmul p χ hχ0 hχm]
    have hchr : IsChr p W (pullbackExtendZero p W hW J hJ χ ^ bt) := by
      refine ⟨fun x hx => ?_, ?_, fun x hx y hy => ?_⟩
      · rw [lc_pow_apply, hψW' x hx, zero_pow (by omega)]
      · rw [lc_pow_apply, hψW 1 W.one_mem]
        have hJ1 : J 1 = 0 := by
          have := hhom 1 W.one_mem 1 W.one_mem
          simpa using this
        rw [hJ1, hχ0, one_pow]
      · rw [lc_pow_apply, lc_pow_apply, lc_pow_apply, hψW _ (W.mul_mem hx hy), hψW x hx, hψW y hy,
          hhom x hx y hy, hχm, mul_pow]
    have hchrord : ∀ x ∈ W, (pullbackExtendZero p W hW J hJ χ ^ bt) x ^ p ^ n = 1 := by
      intro x hx
      rw [lc_pow_apply, hψW x hx, ← pow_mul, mul_comm, pow_mul, hord, one_pow]
    have hψ' : ∀ x, pullbackExtendZero p W hW J hJ (LocallyConstant.comap ⟨b • ΦY, hTc⟩ χ) x =
        (pullbackExtendZero p W hW J hJ χ ^ bt) ((φ ^ p ^ i : MulAut F) x) := by
      intro x
      rw [lc_pow_apply]
      by_cases hx : x ∈ W
      · have hx' : (φ ^ p ^ i : MulAut F) x ∈ W := (hK x).2 hx
        rw [pullbackExtendZero_apply, if_pos hx, hcomap, hψW _ hx', hJΦ x hx, LinearMap.smul_apply, hchi_b]
      · have hx' : (φ ^ p ^ i : MulAut F) x ∉ W := fun h => hx ((hK x).1 h)
        rw [pullbackExtendZero_apply, if_neg hx, hψW' _ hx', zero_pow (by omega)]
    have h1 := hE i n bE (pullbackExtendZero p W hW J hJ χ ^ bt) _ hK hchr hchrord hbE1 (natRep_norm p n _) hψ'
    rw [h1]
    congr 1
    ext x
    rw [lc_pow_apply, lc_pow_apply, ← pow_mul]
    by_cases hx : x ∈ W
    · rw [hψW x hx]
      refine inv_pow_cong p hn (hord _) ?_
      rw [Nat.cast_mul, map_mul, natRep_cong, natRep_cong, ← map_mul, hb, map_one]
    · rw [hψW' x hx, zero_pow (by positivity)]
  intro f g hfg
  obtain ⟨n0, hn0⟩ := exists_level_locallyConstant_lattice (p := p) f
  have hlev : Lev p f (n0 + 1) := d_lev_mono (p := p) hn0 (Nat.le_succ n0)
  choose χ hχ using fun δ : Fin h' → ZMod (p ^ (n0 + 1)) => existsLevelCharacters_holds (p := p) e he (Fin h') (n0 + 1) δ
  have hf := d_fourier_fun he (n0 + 1) f hlev χ (fun δ => (hχ δ).1)
  obtain ⟨c, hc⟩ : ∃ c : (Fin h' → ZMod (p ^ (n0 + 1))) → ℂ_[p], f = ∑ δ, c δ • χ δ := ⟨_, hf⟩
  have hg : g = ∑ δ, c δ • LocallyConstant.comap ⟨b • ΦY, hTc⟩ (χ δ) := by
    ext x
    rw [hfg x, hc, lc_sum_apply, lc_sum_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [LocallyConstant.smul_apply, LocallyConstant.smul_apply, hcomap]
    rfl
  rw [hg, hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_smul, map_smul, latticePushforward_apply, latticePushforward_apply,
    key (n0 + 1) (by omega) δ (χ δ) (hχ δ).1 (hχ δ).2.1 (hχ δ).2.2]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
