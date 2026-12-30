import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FixedFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem twistedOneVarAction_eq (lam : Cp) (σ : G) (φ : MvPowerSeries (Fin 1) Cp) :
    twistedOneVarAction lam (fun x => σ • x) φ = twistedSeries lam (MulSemiringAction.toRingHom G Cp σ) φ := rfl

theorem unitGaussNormOneVar_zero : unitGaussNormOneVar (0 : MvPowerSeries (Fin 1) Cp) = 0 := polyradiusGaussNorm_one_zero

theorem weierstrassUnitRatio_exp (hbd : ∀ b : Cp, ‖b‖ < expConvergenceRadius p → ∀ n : ℕ, 1 ≤ n →
      ‖b ^ n / (n.factorial : Cp)‖ < 1)
    {c β : Cp} (hc0 : c ≠ 0) (hβ : ‖β‖ < expConvergenceRadius p)
    (hT : MvPowerSeries.C c * expOneVarSeries β ∈ unitTateOneVar Cp) :
    weierstrassUnitRatio (MvPowerSeries.C c * expOneVarSeries β) = β := by
  have hco : ∀ t, coeff t (MvPowerSeries.C c * expOneVarSeries β) = c * (β ^ (t 0) / ((t 0).factorial : Cp)) :=
    fun t => MvPowerSeries.coeff_C_mul t _ c
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hsmall : ∀ t : Fin 1 →₀ ℕ, 0 < t 0 → ‖coeff t (MvPowerSeries.C c * expOneVarSeries β)‖ < ‖c‖ := by
    intro t ht
    rw [hco, norm_mul]
    have := hbd β hβ (t 0) ht
    calc ‖c‖ * ‖β ^ t 0 / ((t 0).factorial : Cp)‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left this hcpos
      _ = ‖c‖ := mul_one _
  have hc00 : coeff (0 : Fin 1 →₀ ℕ) (MvPowerSeries.C c * expOneVarSeries β) = c := by
    rw [hco]; simp
  have hg : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (MvPowerSeries.C c * expOneVarSeries β) = ‖c‖ := by
    apply le_antisymm
    · refine polyradiusGaussNorm_le_of_forall_le (norm_nonneg c) fun t => ?_
      rw [fin_one_prod_one_pow, mul_one]
      rcases Nat.eq_zero_or_pos (t 0) with h | h
      · rw [finsupp_fin_one_eq_single₃ t, h, Finsupp.single_zero, hc00]
      · exact (hsmall t h).le
    · have := norm_coeff_le_polyradiusGaussNorm_one hT (0 : Fin 1 →₀ ℕ)
      rwa [hc00] at this
  have hw0 : hasWeierstrassDegree (MvPowerSeries.C c * expOneVarSeries β) 0 := by
    refine ⟨fun h0 => ?_, by rw [Finsupp.single_zero, hc00, hg], fun t ht => by rw [hg]; exact hsmall t ht⟩
    have := hc00; rw [h0, map_zero] at this; exact hc0 this.symm
  rw [weierstrassUnitRatio_eq_of_hasWeierstrassDegree_zero hT hw0, linearConstCoeffRatio, hco, hc00]
  simp only [Finsupp.single_eq_same, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  field_simp

theorem norm_character_twist_sub_le (hEv : specializationProps S) {H : Subgroup G} (hFc : IsClosed (S.fix H : Set Cp))
    (hF'F : S.F' ≤ S.fix H) {u0 : Fin S.e → Cp} (hadm : isAdmissiblePoint S u0) {g k : S.PS}
    (hg : g ∈ S.PolydiscTateAlgebra (S.fix H)) (hk : k ∈ S.PolydiscTateAlgebra (S.fix H))
    (hgg : unitGaussNormOneVar (specializeSeries S u0 g) = S.gauss g) (hkk : unitGaussNormOneVar (specializeSeries S u0 k) = S.gauss k)
    (hgpos : 0 < S.gauss g) (hkpos : 0 < S.gauss k)
    (a : padicRationalSpace p S.h) (ε : ℝ) {σ : G} (hσ : σ ∈ H) (ht : S.act σ a - a ∈ S.T)
    (hhyp : S.gauss (S.semilinearActPowerSeries σ g * S.expLin (S.lin (S.act σ a - a)) * k - g * S.semilinearActPowerSeries σ k) ≤
      ε * S.gauss k * S.gauss (S.semilinearActPowerSeries σ k))
    (hε' : ε * S.gauss k / S.gauss g < 1) :
    ‖S.ι (S.chi σ : ℤ_[p]) * σ • (weierstrassUnitRatio (specializeSeries S u0 g) - weierstrassUnitRatio (specializeSeries S u0 k) +
        S.vr * S.be a) - (weierstrassUnitRatio (specializeSeries S u0 g) - weierstrassUnitRatio (specializeSeries S u0 k) + S.vr * S.be a)‖ ≤
      ε * S.gauss k / S.gauss g := by
  obtain ⟨hbd, hexpOP, hEvF⟩ := hEv
  obtain ⟨hmemT, hmul, hle, hequiv, hexp⟩ := hEvF _ hFc hF'F u0 hadm
  set t := S.act σ a - a with htdef
  set g0 := specializeSeries S u0 g with hyp405
  set k0 := specializeSeries S u0 k with hyp433
  set lamσ : Cp := S.ι (S.chi σ : ℤ_[p]) with hlamσ
  set m := MulSemiringAction.toRingHom G Cp σ with hm
  have hlamσn : ‖lamσ‖ = 1 := iota_unit S (S.chi σ)
  have hmn : ∀ x, ‖m x‖ = ‖x‖ := fun x => S.isom σ x
  have hg0T := (hmemT g hg).1
  have hk0T := (hmemT k hk).1
  have hσg := semilinearActPowerSeries_mem_OP_fix S hσ hg
  have hσk := semilinearActPowerSeries_mem_OP_fix S hσ hk
  have hE : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra (S.fix H) := mem_OP_of_subfield_le S hF'F (hexpOP t ht)
  obtain ⟨c, hc0, hc⟩ := hexp t ht
  set β := S.vr * S.be t with hβ
  have hevσg : specializeSeries S u0 (S.semilinearActPowerSeries σ g) = twistedSeries lamσ m g0 := hequiv σ g hg
  have hevσk : specializeSeries S u0 (S.semilinearActPowerSeries σ k) = twistedSeries lamσ m k0 := hequiv σ k hk
  have hX : specializeSeries S u0 (S.semilinearActPowerSeries σ g * S.expLin (S.lin t) * k - g * S.semilinearActPowerSeries σ k) =
      twistedSeries lamσ m g0 * (MvPowerSeries.C c * expOneVarSeries β) * k0 - g0 * twistedSeries lamσ m k0 := by
    rw [(hmul _ (mul_mem (mul_mem hσg hE) hk) _ (mul_mem hg hσk)).2,
      (hmul _ (mul_mem hσg hE) _ hk).1, (hmul _ hσg _ hE).1, (hmul _ hg _ hσk).1, hevσg, hevσk, hc]
  have hXmem : S.semilinearActPowerSeries σ g * S.expLin (S.lin t) * k - g * S.semilinearActPowerSeries σ k ∈ S.PolydiscTateAlgebra (S.fix H) :=
    sub_mem (mul_mem (mul_mem hσg hE) hk) (mul_mem hg hσk)
  have hyp408 : g0 ≠ 0 := by intro h; rw [← hgg, h, unitGaussNormOneVar_zero] at hgpos; exact lt_irrefl _ hgpos
  have hk0ne : k0 ≠ 0 := by intro h; rw [← hkk, h, unitGaussNormOneVar_zero] at hkpos; exact lt_irrefl _ hkpos
  have htwg := weierstrass_degree_of_coeff_norm_eq (twF_norm hlamσn hmn g0) hg0T
  have htwk := weierstrass_degree_of_coeff_norm_eq (twF_norm hlamσn hmn k0) hk0T
  have htwgne : twistedSeries lamσ m g0 ≠ 0 := by
    intro h
    have := htwg.2.1; rw [h, polyradiusGaussNorm_one_zero] at this
    have h2 : unitGaussNormOneVar g0 = 0 := this.symm
    rw [hgg] at h2; linarith
  have htwkne : twistedSeries lamσ m k0 ≠ 0 := by
    intro h
    have := htwk.2.1; rw [h, polyradiusGaussNorm_one_zero] at this
    have h2 : unitGaussNormOneVar k0 = 0 := this.symm
    rw [hkk] at h2; linarith
  have hexT : MvPowerSeries.C c * expOneVarSeries β ∈ unitTateOneVar Cp := by rw [← hc]; exact (hmemT _ hE).1
  have hexne : MvPowerSeries.C c * expOneVarSeries β ≠ 0 := by
    intro h
    have h1 : coeff (0 : Fin 1 →₀ ℕ) (MvPowerSeries.C c * expOneVarSeries β) = c := by
      rw [MvPowerSeries.coeff_C_mul]
      show c * (β ^ ((0 : Fin 1 →₀ ℕ) 0) / (((0 : Fin 1 →₀ ℕ) 0).factorial : Cp)) = c
      simp
    rw [h, map_zero] at h1; exact hc0 h1.symm
  have hG1T : g0 * twistedSeries lamσ m k0 ∈ unitTateOneVar Cp := mul_mem hg0T htwk.1
  have hprodMemTate : twistedSeries lamσ m g0 * (MvPowerSeries.C c * expOneVarSeries β) ∈ unitTateOneVar Cp :=
    mul_mem htwg.1 hexT
  have hG2T : twistedSeries lamσ m g0 * (MvPowerSeries.C c * expOneVarSeries β) * k0 ∈ unitTateOneVar Cp :=
    mul_mem hprodMemTate hk0T
  have hg1G1 : unitGaussNormOneVar (g0 * twistedSeries lamσ m k0) = S.gauss g * S.gauss k := by
    show polyradiusGaussNorm _ _ = _
    rw [polyradiusGaussNorm_mul (fun _ => one_pos) hg0T htwk.1, htwk.2.1]
    exact congrArg₂ (· * ·) hgg hkk
  have htwistedProdNe : g0 * twistedSeries lamσ m k0 ≠ 0 := by
    intro h; rw [h, unitGaussNormOneVar_zero] at hg1G1
    have := mul_pos hgpos hkpos; linarith
  have hclose : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
      (twistedSeries lamσ m g0 * (MvPowerSeries.C c * expOneVarSeries β) * k0 - g0 * twistedSeries lamσ m k0) ≤
      ε * S.gauss k / S.gauss g * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (g0 * twistedSeries lamσ m k0) := by
    have h1 := hle _ hXmem
    rw [hX] at h1
    have h2 := h1.trans hhyp
    rw [gauss_semilinearActPowerSeries₂] at h2
    show unitGaussNormOneVar _ ≤ ε * S.gauss k / S.gauss g * unitGaussNormOneVar _
    rw [hg1G1]
    calc _ ≤ ε * S.gauss k * S.gauss k := h2
      _ = ε * S.gauss k / S.gauss g * (S.gauss g * S.gauss k) := by field_simp
  have hstab := norm_weierstrassUnitRatio_sub_le hG1T hG2T htwistedProdNe hε' hclose
  have hL2 : weierstrassUnitRatio (twistedSeries lamσ m g0 * (MvPowerSeries.C c * expOneVarSeries β) * k0) =
      lamσ * m (weierstrassUnitRatio g0) + β + weierstrassUnitRatio k0 := by
    rw [weierstrassUnitRatio_mul hprodMemTate hk0T (mul_ne_zero htwgne hexne) hk0ne,
      weierstrassUnitRatio_mul htwg.1 hexT htwgne hexne, lam_twF hlamσn m hmn hg0T hyp408,
      weierstrassUnitRatio_exp hbd hc0 (norm_vr_mul_be_lt_expConvergenceRadius S ht) hexT]
  have hL1 : weierstrassUnitRatio (g0 * twistedSeries lamσ m k0) = weierstrassUnitRatio g0 + lamσ * m (weierstrassUnitRatio k0) := by
    rw [weierstrassUnitRatio_mul hg0T htwk.1 hyp408 htwkne, lam_twF hlamσn m hmn hk0T hk0ne]
  rw [hL2, hL1] at hstab
  have hvr : σ • S.vr = S.vr := S.K'_fix σ _ S.varrho_mem
  have hbeta : β = S.vr * (lamσ * σ • S.be a - S.be a) := by
    rw [hβ, htdef, be_sub_eq_sub, be_act_eq]
  have hmx : ∀ x, m x = σ • x := fun x => rfl
  rw [hmx, hmx] at hstab
  have hid : lamσ * σ • (weierstrassUnitRatio g0 - weierstrassUnitRatio k0 + S.vr * S.be a) -
      (weierstrassUnitRatio g0 - weierstrassUnitRatio k0 + S.vr * S.be a) =
      lamσ * σ • weierstrassUnitRatio g0 + β + weierstrassUnitRatio k0 - (weierstrassUnitRatio g0 + lamσ * σ • weierstrassUnitRatio k0) := by
    rw [hbeta, smul_add, smul_sub, smul_mul', hvr]
    ring
  rw [hid]; exact hstab

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
