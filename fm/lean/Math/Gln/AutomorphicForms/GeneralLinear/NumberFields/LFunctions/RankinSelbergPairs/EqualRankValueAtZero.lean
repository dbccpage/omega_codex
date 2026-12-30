import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs.Injective
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {L : Place v} {β : Multiset ℂ} {A B C W W' : GLv v n → ℂ} {a b c : ℂ} {Φ : (Fin n → kv v) → ℂ}

variable (L β A a) in
structure Lim : Prop where
  sm : SmN v A
  conv : Converges L.μ L.ϖ n A
  lim : Tendsto (fun σ : ℝ => eulerFactorPolynomial β (qs v σ) * zeta L.μ L.ϖ n A σ) (𝓝[>] 0) (𝓝 a)

theorem laurent_cont {F} (h : F ∈ laurent v) : Continuous F := by
  induction h using Submodule.span_induction with
  | mem F h =>
    obtain ⟨j, rfl⟩ := h
    simp only [EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul]; fun_prop
  | zero => exact continuous_zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_smul c
theorem of_ratio {F} (s : SmN v A) (h : IsRatio L.μ L.ϖ n β A F) : Lim L β A (F 0) :=
  ⟨s, h.2.1, ((((laurent_cont h.1).comp continuous_ofReal).tendsto 0).mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun σ hσ => h.2.2 σ hσ)⟩
theorem Lim.cont (h : Lim L β A a) (s : ℂ) : Continuous (power n A s) := let ⟨_, t0, ht⟩ := (smoothUnipotentInvariant_power n h.sm s).2; (isLocallyConstant_of_smoothOfLevel t0 ht).continuous
theorem Lim.summable (h : Lim L β A a) {σ : ℝ} (hσ : 0 < σ) : Summable fun l => ‖cell L.μ L.ϖ (power n A σ) l‖ :=
  (h.conv σ hσ).norm.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cell_le L _)
theorem Lim.add (hA : Lim L β A a) (hB : Lim L β B b) (hC : Lim L β C c) (z : ℂ) (e : ∀ g, C g = z * A g + B g) : c = z * a + b := by
  refine tendsto_nhds_unique hC.lim (((hA.lim.const_mul z).add hB.lim).congr' (eventually_mem_nhdsWithin.mono fun σ hσ => ?_))
  have : power n C σ = (fun g => z * power n A σ g) + power n B σ := funext fun g => by simp only [power, e, Pi.add_apply]; ring
  simp only [zeta, this, cell_add L (A := fun g => z * power n A σ g) (continuous_const.mul (hA.cont σ)) (hB.cont σ), cell_smul]
  rw [((hA.summable hσ).of_norm.mul_left z).tsum_add (hB.summable hσ).of_norm, tsum_mul_left]; ring
theorem Lim.move (i : St_invariant K) (hA : Lim L β A a) (hB : Lim L β B b) (g : GLv v n) (e : ∀ h, B h = A (h * g)) : b = a := by
  have t : Tendsto (fun σ : ℝ => exp (σ * Real.log ‖g.val.det‖)) (𝓝[>] 0) (𝓝 1) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine (one_mul b).symm.trans (tendsto_nhds_unique (t.mul hB.lim) (hA.lim.congr' (eventually_mem_nhdsWithin.mono fun σ hσ => ?_)))
  have d : ∀ h : GLv v n, ‖h.val.det‖ ≠ 0 := fun h => norm_ne_zero_iff.2 (GeneralLinearGroup.det h).ne_zero
  have : (fun h => power n A σ (h * g)) = fun h => exp (σ * Real.log ‖g.val.det‖) * power n B σ h := funext fun h => by
    simp only [power, e, Units.val_mul, det_mul, norm_mul, Real.log_mul (d h) (d g), ofReal_add, mul_add, exp_add, sub_self, zero_div, sub_zero]; ring
  simp only [zeta, ← (i v L n _ g (smoothUnipotentInvariant_power n hA.sm σ) (hA.conv σ hσ)).tsum_eq, this, cell_smul, tsum_mul_left]; ring
theorem Lim.dom {r r' : GLv v n → ℝ} (hA : Lim L β A a) (hB : Lim L β (fun g => r g) 0) (hC : Lim L β (fun g => r' g) 0) (r0 : ∀ g, 0 ≤ r g) (r0' : ∀ g, 0 ≤ r' g) (e : ∀ g, ‖A g‖ ≤ r g + r' g) : a = 0 := by
  refine norm_le_zero_iff.1 (le_of_tendsto_of_tendsto hA.lim.norm (by simpa only [norm_zero, add_zero] using hB.lim.norm.add hC.lim.norm) (eventually_mem_nhdsWithin.mono fun σ hσ => ?_))
  have pw : ∀ ρ : GLv v n → ℝ, power n (fun g => ρ g) σ = fun g => ((ρ g * Real.exp (σ * Real.log ‖g.val.det‖) : ℝ) : ℂ) := fun ρ => funext fun g => by simp [power]
  have ab : ∀ {ρ : GLv v n → ℝ}, (∀ g, 0 ≤ ρ g) → ‖zeta L.μ L.ϖ n (fun g => ρ g) σ‖ = ∑' l, ‖cell L.μ L.ϖ (power n (fun g => ρ g) σ) l‖ := fun {ρ} h => by
    rw [zeta, pw, tsum_congr (cell_nonneg L fun g => mul_nonneg (h g) (Real.exp_nonneg _)), ← ofReal_tsum, norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul, ← mul_add]
  gcongr
  rw [ab r0, ab r0', ← (hB.summable hσ).tsum_add (hC.summable hσ)]
  refine tsum_of_norm_bounded ((hB.summable hσ).add (hC.summable hσ)).hasSum fun l => le_trans ?_ (norm_add_le _ _)
  have c := (hB.cont σ).add (hC.cont σ)
  rw [← cell_add L (hB.cont σ) (hC.cont σ)]
  refine (cell_mono L (continuous_re.comp c) (fun g => ?_) l).trans_eq ?_
  · simp only [pw, Function.comp, Pi.add_apply, add_re, ofReal_re, ← add_mul]
    rw [power, norm_mul, norm_exp]
    exact mul_le_mul (e g) (by simp) (by positivity) (add_nonneg (r0 g) (r0' g))
  · congr 2; funext g; simp only [pw, Function.comp, Pi.add_apply, add_re, ofReal_re, ofReal_add]

def Test (Φ : (Fin n → kv v) → ℂ) : Prop := IsLocallyConstant Φ ∧ HasCompactSupport Φ
theorem Test.add {Ψ} (h : Test Φ) (h' : Test Ψ) (z : ℂ) : Test fun x => z * Φ x + Ψ x := ⟨((IsLocallyConstant.const z).mul h.1).add h'.1, h.2.mul_left.add h'.2⟩
theorem Test.move (h : Test Φ) (g : GLv v n) : Test fun x => Φ (x ᵥ* g.val) :=
  let e : (Fin n → kv v) ≃ₜ (Fin n → kv v) := ⟨⟨(· ᵥ* g.val), (· ᵥ* g⁻¹.val), fun x => by simp, fun x => by simp⟩, continuous_id.matrix_vecMul continuous_const, continuous_id.matrix_vecMul continuous_const⟩
  ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩
theorem Test.dom (L : Place v) (h : Test Φ) (h0 : Φ 0 = 0) : ∃ Ψ z, ∃ ρ : (Fin n → kv v) → ℝ, Test Ψ ∧ ∀ x, -1 * Ψ (x ᵥ* (blockScalarDiagonal n z : GLv v n).val) + Ψ x = ρ x ∧ ‖Φ x‖ ≤ ρ x := by
  obtain ⟨M, hM⟩ := h.1.continuous.bounded_above_of_compact_support h.2
  obtain ⟨R, R0, hR⟩ := h.2.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨ε, ε0, hε⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h.1.eventually_eq 0)
  obtain ⟨c, e, S, le⟩ := L.exists_scale (lt_min ε0 (inv_pos.2 R0))
  have e0 : 0 < ‖e.val‖ := norm_pos_iff.2 e.ne_zero
  refine ⟨fun x => M * ballTruncatedRowCharacter L.ψ e⁻¹ 0 0 x + 0, e⁻¹ * e⁻¹, fun x => if ‖x‖ ≤ ‖e.val‖ then 0 else if ‖x‖ ≤ ‖e.val‖⁻¹ then M else 0,
    Test.add (isLocallyConstant_hasCompactSupport_wave L _ _ _) ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩ _, fun x => ⟨?_, ?_⟩⟩
  · have : ‖x ᵥ* (blockScalarDiagonal n (e⁻¹ * e⁻¹) : GLv v n).val‖ ≤ ‖e.val‖⁻¹ ↔ ‖x‖ ≤ ‖e.val‖ := by
      rw [show x ᵥ* (blockScalarDiagonal n (e⁻¹ * e⁻¹) : GLv v n).val = (e.val⁻¹ * e.val⁻¹) • x by ext i; simp [blockScalarDiagonal, vecMul_diagonal, mul_comm], norm_smul, norm_mul, norm_inv, mul_assoc,
        mul_le_iff_le_one_right (inv_pos.2 e0), inv_mul_le_one₀ e0]
    simp only [ballTruncatedRowCharacter, sub_zero, Units.val_inv_eq_inv_val, norm_inv, this, dotProduct_zero, AddChar.map_zero_eq_one]
    split_ifs with h1 h2
    · simp
    · exact (h2 (h1.trans (S.1.le.trans (one_le_inv₀ e0 |>.2 S.1.le)))).elim
    all_goals simp
  · dsimp only
    split_ifs with h1 h2
    · rw [hε (by simpa using h1.trans (le.trans (min_le_left _ _))), h0, norm_zero]
    · exact hM x
    · rw [image_eq_zero_of_notMem_tsupport fun m => h2 ((hR x m).trans ((le_inv_comm₀ R0 e0).2 (le.trans (min_le_right _ _)))), norm_zero]

def prod (W W' : GLv v n → ℂ) (Φ : (Fin n → kv v) → ℂ) (h : GLv v n) : ℂ := W h * conj (W' h) * Φ (lastRow₄ h)
theorem left_eq : (⟨W, fun h => conj (W' h), Φ⟩ : Datum v n n).left le_rfl = prod W W' Φ := funext fun h => by simp [Datum.left, prod, up_self]
theorem smoothUnipotentInvariant_prod (h : IsWhittaker L.ψ W) (h' : IsWhittaker L.ψ W') (T : Test Φ) : SmN v (prod W W' Φ) := by
  obtain ⟨l, t, t0, ht⟩ := h
  obtain ⟨l', t', t0', ht'⟩ := h'
  obtain ⟨r, r0, hr⟩ := levelInvariant_row T.1 T.2
  obtain ⟨s, s0, -, a, b⟩ := exists_small t0 t0'
  obtain ⟨s', s0', -, c, d⟩ := exists_small s0 r0
  refine ⟨fun u g hu => ?_, s', s0', smoothOfLevel_iff.2 fun k hk g => ?_⟩
  · rw [prod, l u g hu, l' u g hu, lastRow_unipotent_mul₄ hu, map_mul, mul_mul_mul_comm, mul_conj', L.self.norm]; simp [prod]
  · rw [prod, smoothOfLevel_iff.1 ht k (Kl_mono (c.trans a) hk), smoothOfLevel_iff.1 ht' k (Kl_mono (c.trans b) hk), lastRow_mul₂, hr k (Kl_mono d hk), prod]

theorem vanish (i : St_invariant K) (hz : ∀ z g, ‖W (g * blockScalarDiagonal n z)‖ = ‖W g‖) (hz' : ∀ z g, ‖W' (g * blockScalarDiagonal n z)‖ = ‖W' g‖) (H : ∀ Φ, Test Φ → ∃ a, Lim L β (prod W W Φ) a)
    (H' : ∀ Φ, Test Φ → ∃ a, Lim L β (prod W' W' Φ) a) (T : Test Φ) (h0 : Φ 0 = 0) (h : Lim L β (prod W W' Φ) a) : a = 0 := by
  obtain ⟨Ψ, z, ρ, TΨ, hρ⟩ := T.dom L h0
  have ρ0 x := (norm_nonneg _).trans (hρ x).2
  have one : ∀ {W : GLv v n → ℂ}, (∀ z g, ‖W (g * blockScalarDiagonal n z)‖ = ‖W g‖) → (∀ Φ, Test Φ → ∃ a, Lim L β (prod W W Φ) a) → Lim L β (fun g => ((‖W g‖ ^ 2 * ρ (lastRow₄ g) : ℝ) : ℂ)) 0 := fun {W} hz H => by
    obtain ⟨a, ha⟩ := H _ TΨ
    obtain ⟨b, hb⟩ := H _ (TΨ.move (blockScalarDiagonal n z))
    obtain ⟨c, hc⟩ := H _ ((TΨ.move (blockScalarDiagonal n z)).add TΨ (-1))
    rw [hb.add ha hc (-1) fun g => by simp only [prod]; ring, ha.move i hb (blockScalarDiagonal n z) fun g => by simp only [prod, mul_conj', hz, lastRow_mul₂], neg_one_mul, neg_add_cancel] at hc
    convert hc using 2 with g
    simp only [prod, mul_conj', (hρ _).1]; simp
  refine h.dom (one hz H) (one hz' H') (fun g => mul_nonneg (sq_nonneg _) (ρ0 _)) (fun g => mul_nonneg (sq_nonneg _) (ρ0 _)) fun g => ?_
  rw [prod, norm_mul, norm_mul, norm_conj, ← add_mul]
  exact mul_le_mul (by nlinarith [sq_nonneg (‖W g‖ - ‖W' g‖), sq_nonneg ‖W g‖, sq_nonneg ‖W' g‖]) (hρ _).2 (norm_nonneg _) (by positivity)

end GeneralLinearForms.Pairs.Injective
