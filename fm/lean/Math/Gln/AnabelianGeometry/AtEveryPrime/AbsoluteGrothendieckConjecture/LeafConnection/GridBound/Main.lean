import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem r2_last_atEveryPrime (hPr : LogarithmicDerivativeProjectionBoundAtEveryPrime p) (hTP : ConstantIndependentOfOpenSubgroupAtEveryPrime p) : AlmostInvariantLowLevelBoundAtEveryPrime p := by
  classical
  intro hp3 g m G B Y H C0 hH
  obtain ⟨A0, l, hl1, hl2, hl⟩ := Y.tn H hH
  set A : ℝ := max A0 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  have hlA : ∀ k, ∀ x ∈ characterKernelFixedField Y H, ‖l k x‖ ≤ A * ‖x‖ := fun k x hx =>
    (hl k x hx).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hs : ∀ k, ∀ x ∈ characterKernelFixedField Y H, ∀ c : ℂ_[p], l k (G.io c * x) = c * l k x := fun k x hx => (hl k x hx).2.1
  have ha : ∀ k, ∀ x ∈ characterKernelFixedField Y H, ∀ y ∈ characterKernelFixedField Y H, l k (x + y) = l k x + l k y :=
    fun k x hx => (hl k x hx).2.2.1
  obtain ⟨s, hs0, hsep⟩ := r2_sep B
  choose cT hcT using fun j => hTP hp3 B.H0 B.H0_open _ (r2_wt_ne B j) B.h B.ρ B.ρ_cont
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set Q : ℝ := 1 + ∑ j, (p : ℝ) ^ cT j with hQ
  have hQ0 : ∀ j, (p : ℝ) ^ cT j ≤ Q := fun j => le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := fun j => (p : ℝ) ^ cT j) (fun _ _ => by positivity) (Finset.mem_univ j))
  have hQ1 : 0 < Q := by positivity
  set D : ℝ := 2 * |C0| + 1 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg C0; linarith
  refine ⟨max 1 (Q * A * (2 * |C0|) / s), le_max_left _ _, fun r ν hG hN hder => ?_⟩
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ Q * A * (η * D) < s := by
    have hq : 0 < Q * A * D := by positivity
    refine ⟨min (1 / 2) (s / (2 * (Q * A * D))), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc _ = min (1 / 2) (s / (2 * (Q * A * D))) * (Q * A * D) := by ring
      _ ≤ s / (2 * (Q * A * D)) * (Q * A * D) := mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le
      _ = s / 2 := by field_simp
      _ < s := half_lt_self hs0
  obtain ⟨hpos, hP1⟩ := hPr hp3 g m G B Y H C0 hH r ν hG hN hder
  obtain ⟨H', hH'o, hH'le, hP2⟩ := hP1 η hη0
  obtain ⟨htw, hE1⟩ := r2_pt g m G B.H0 Y H r B.wt hH fun j => ⟨(hG j).1, (hG j).2.1⟩
  obtain ⟨H'', hH''o, hE2⟩ := hE1 η hη0
  choose ν0 hν0 using fun j => hcT j ((H' ⊓ H'').map Y.res) (Y.res_open _ (hH'o.inter hH''o))
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (A * D / s) hp1
  refine ⟨n1 + ∑ j, ν0 j, fun k j a hk haj u hu v hv hv0 ε hε => ?_⟩
  have hνv := hpos v hv hv0
  have h00 : ν 0 = 0 := le_antisymm (hN.2.1 0 0 le_rfl CoordinateNorm.DLe_zero_series) (hN.1 0 ⟨0, CoordinateNorm.DLe_zero_series⟩).1
  have hε0 : 0 ≤ ε := by
    have h1 := hε 1 H.one_mem 0 (by
      have : (⟨Y.res 1, Y.res_mem 1⟩ : B.H0) = 1 := Subtype.ext (map_one _)
      rw [LatticeWithFormBasis.ac, this]; simp)
    have h2 : ∀ f, Y.act B.wt 1 f = f := fun f => by
      ext I
      rw [Gal.act, AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.coeff_seriesTwist]
      simp [galois_character_one]
    rw [h2, h2, CoordinateNorm.bracket_zero_eq_one (beta_0 B), mul_one, sub_self, h00] at h1
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  by_cases hu0 : u = 0
  · rw [hu0, h00]; positivity
  have hνu := hpos u hu hu0
  obtain ⟨vv, hvv, a0, ha0, rfl⟩ := r2_prim j a haj
  obtain ⟨n, rfl⟩ : ∃ n, k = vv + n := ⟨k - vv, by omega⟩
  obtain ⟨i, hi⟩ := hsep a0 ha0
  have hni : ν0 i ≤ n := by
    have := Finset.single_le_sum (f := ν0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  obtain ⟨gq, kq, hgF, hkF, hk0, hgk, hrel⟩ := hP2 u hu v hv hu0 hv0 (functionalVariableIndex B i)
  obtain ⟨P, hPF, -, hN0, hkP, hev, hnear⟩ := hE2 kq hkF hk0
  set N := polyGaussNorm₂ r kq with hNdef
  have hgD : polyGaussNorm₂ r gq ≤ D * N := hgk.trans (mul_le_mul_of_nonneg_right
    (by have := le_abs_self C0; linarith) hN0.le)
  set y : G.CC := MvPolynomial.eval P gq / MvPolynomial.eval P kq with hy
  have hyF : y ∈ characterKernelFixedField Y H := div_mem (r2_eval_F B Y H P hPF gq hgF) (r2_eval_F B Y H P hPF kq hkF)
  have hyD : ‖y‖ ≤ D := by rw [hy, norm_div, hkP, div_le_iff₀ hN0]; exact (hev gq).trans hgD
  set c : ℂ_[p] := ((p : ℂ_[p]) ^ n)⁻¹ with hc
  have hcn : ‖c‖ = (p : ℝ) ^ n := by
    rw [← G.io_norm, hc, map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, G.norm_p, inv_pow, inv_inv]
  set x : G.CC := G.io c * B.β (functionalVariableIndex B i) a0 with hx
  have hxF : x ∈ characterKernelFixedField Y H := mul_mem (io_mem_F Y H _) (beta_F B Y H _ _)
  set o := l (functionalOptionIndex B i) (x + y) with ho
  have ho1 : o = c * form (r2_φ B i) a0 + l (functionalOptionIndex B i) y := by
    rw [ho, ha _ _ hxF _ hyF, hx, hs _ _ (beta_F B Y H _ _), r2_fun B Y H l hl1 hl2 hs ha]
  have norms_le_uniformBound : (p : ℝ) ^ n * s ≤ ‖o‖ := by
    have h1 : (p : ℝ) ^ n * s ≤ ‖c * form (r2_φ B i) a0‖ := by
      rw [norm_mul, hcn]; exact mul_le_mul_of_nonneg_left hi (by positivity)
    have h2 : ‖l (functionalOptionIndex B i) y‖ < (p : ℝ) ^ n * s := by
      refine ((hlA _ _ hyF).trans (mul_le_mul_of_nonneg_left hyD (by linarith))).trans_lt ?_
      rw [← div_lt_iff₀ hs0]
      exact hn1.trans_le (pow_le_pow_right₀ hp1.le (by omega))
    rw [ho1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h2.trans_le h1).ne']
    exact h1.trans (le_max_left _ _)
  set μ : ℝ := max (2 * |C0| * (ε * ν v / ν u)) (η * D) with hμ
  have hT := hν0 i n hni o (A * μ) fun σ0 hσ0 hlat _ => by
    obtain ⟨σ, ⟨hσ1, hσ2⟩, hσ⟩ := Subgroup.mem_map.1 hσ0
    have hσH : σ ∈ H := hH'le hσ1
    obtain rfl : σ0 = ⟨Y.res σ, Y.res_mem σ⟩ := Subtype.ext hσ.symm
    choose t ht using hlat a0
    have ht0 : B.ac Y σ a0 - a0 = (p : ℤ_[p]) ^ n • t := funext fun j => by simpa [LatticeWithFormBasis.ac] using ht j
    have ht1 : B.ac Y σ ((p : ℤ_[p]) ^ vv • a0) - (p : ℤ_[p]) ^ vv • a0 = (p : ℤ_[p]) ^ (vv + n) • t := by
      rw [pow_add, mul_smul, ← ht0, smul_sub, LatticeWithFormBasis.ac, LatticeWithFormBasis.ac, map_smul]
    have hq : ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) / (ν u * ν v) ≤ ε * ν v / ν u := by
      rw [div_le_div_iff₀ (mul_pos hνu hνv) hνu]
      have := mul_le_mul_of_nonneg_right (hε σ hσH t ht1) hνu.le
      nlinarith
    have hq0 : 0 ≤ ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) / (ν u * ν v) := by
      refine div_nonneg (hN.1 _ ?_).1 (by positivity)
      exact CoordinateNorm.groupRing_le_characterSumSubring (fun i => (hG i).1.le) (beta_map_add B) ⊤ (Y.RestrictionKernelFixedSet H)
        (sub_mem (mul_mem (mul_mem (act_mem_Gp B Y H hσH hu) (br_mem_Gp B _ t)) hv)
          (mul_mem hu (act_mem_Gp B Y H hσH hv)))
    have hE := (hev _).trans (hrel σ hσ1 t)
    rw [htw] at hE
    simp only [map_add, map_sub, map_mul, MvPolynomial.eval_C] at hE
    have hz := r2_quot (g2 := σ • MvPolynomial.eval P gq) (k2 := σ • MvPolynomial.eval P kq) (D := D) hN0 hη0.le hη1
      (norm_gal_ch_eq_one Y σ _) hkP (by rw [Y.isom, hkP]) ((hev _).trans (by rw [htw]; exact hgD))
      ((hnear σ hσ2 gq).trans (mul_le_mul_of_nonneg_left hgD hη0.le)) (hnear σ hσ2 kq) hE
    have hz2 : max (max (2 * C0 * (ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) / (ν u * ν v))) η)
        (η * D) ≤ μ := by
      refine max_le (max_le (le_max_of_le_left ?_) (le_max_of_le_right (by nlinarith))) (le_max_right _ _)
      have := le_abs_self C0
      have := abs_nonneg C0
      nlinarith
    have hxσ : Y.ch σ (B.wt (functionalVariableIndex B i)) * σ • x - x = B.β (functionalVariableIndex B i) t := by
      have hcf : σ • G.io c = G.io c := by
        rw [hc, map_inv₀, map_pow, map_natCast, smul_inv'', smul_pow']
        exact congrArg (fun z => (z ^ n)⁻¹) (map_natCast (MulSemiringAction.toRingHom Y.Γ G.CC σ) p)
      have h1 : B.β (functionalVariableIndex B i) (B.ac Y σ a0) = B.β (functionalVariableIndex B i) a0 + (p : G.CC) ^ n * B.β (functionalVariableIndex B i) t := by
        rw [sub_eq_iff_eq_add'] at ht0
        rw [ht0, beta_map_add, beta_map_smul]; simp
      have hpc : G.io c * (p : G.CC) ^ n = 1 := by
        rw [hc, map_inv₀, map_pow, map_natCast]
        exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
      rw [hx, smul_mul', hcf, mul_left_comm, ← beta_ac, h1, mul_add, ← mul_assoc, hpc]; ring
    have hF1 : σ • (x + y) ∈ characterKernelFixedField Y H := smul_mem_characterKernelFixedField Y H hσH (add_mem hxF hyF)
    have hF2 : Y.ch σ (B.wt (functionalVariableIndex B i)) * σ • (x + y) - (x + y) ∈ characterKernelFixedField Y H :=
      sub_mem (mul_mem (ch_mem_F Y H σ _) hF1) (add_mem hxF hyF)
    have e1 : chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ B.wt (functionalVariableIndex B i) * ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o - o =
        l (functionalOptionIndex B i) (Y.ch σ (B.wt (functionalVariableIndex B i)) * σ • (x + y) - (x + y)) := by
      have h1 := ha (functionalOptionIndex B i) _ hF2 _ (add_mem hxF hyF)
      rw [sub_add_cancel, ch_eq_io_chi_zpow, hs _ _ hF1, (hl _ _ (add_mem hxF hyF)).2.2.2 σ hσH] at h1
      rw [ch_eq_io_chi_zpow, ho, h1]; ring
    have e2 : Y.ch σ (B.wt (functionalVariableIndex B i)) * σ • (x + y) - (x + y) =
        Y.ch σ (B.wt (functionalVariableIndex B i)) * (σ • MvPolynomial.eval P gq / σ • MvPolynomial.eval P kq) - y +
          B.β (functionalVariableIndex B i) t := by
      have hyσ : σ • y = σ • MvPolynomial.eval P gq / σ • MvPolynomial.eval P kq :=
        map_div₀ (MulSemiringAction.toRingHom Y.Γ G.CC σ) _ _
      rw [← hxσ, smul_add, hyσ]; ring
    change ‖chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ B.wt (functionalVariableIndex B i) * ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o - o‖ ≤ _
    rw [e1]
    refine (hlA _ _ hF2).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [e2]
    exact hz.trans hz2
  have hμ0 : 0 ≤ μ := le_max_of_le_right (by positivity)
  have h3 : s ≤ Q * A * μ := by
    rw [Real.rpow_add hp0, Real.rpow_natCast, mul_assoc] at hT
    have := le_of_mul_le_mul_left (norms_le_uniformBound.trans hT) (by positivity)
    calc s ≤ _ := this
      _ ≤ Q * (A * μ) := mul_le_mul_of_nonneg_right (hQ0 i) (by positivity)
      _ = _ := by ring
  have h4 : s ≤ Q * A * (2 * |C0| * (ε * ν v / ν u)) := by
    rcases le_total (2 * |C0| * (ε * ν v / ν u)) (η * D) with h | h
    · rw [hμ, max_eq_right h] at h3; linarith
    · rwa [hμ, max_eq_left h] at h3
  calc ν u ≤ Q * A * (2 * |C0|) / s * ε * ν v := by
        have e : Q * A * (2 * |C0| * (ε * ν v / ν u)) = Q * A * (2 * |C0|) * ε * ν v / ν u := by ring
        rw [e, le_div_iff₀ hνu] at h4
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hs0]
        linarith
    _ ≤ _ := by gcongr; exact le_max_right _ _

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
