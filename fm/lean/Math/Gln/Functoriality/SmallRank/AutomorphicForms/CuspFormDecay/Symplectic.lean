import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CuspFormDecay
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover EisensteinContinuation.K EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable (S0 n) in
def TrivialFinitePartSubgroup : Subgroup (GA F S0 n) where
  carrier := {g | fiP g = 1}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    show fiP _ = 1
    rw [finitePart_mul₂, ha, hb, one_mul]
  inv_mem' {a} ha := by
    show fiP _ = 1
    rw [finitePart_inv, ha, inv_one]
theorem smoothKernel_of_symplecticTestFunction {α : GA F S0 n → ℂ} (h : IsJointlySmoothTestFunction α) : Ker (Mx F n) (TrivialFinitePartSubgroup S0 n) dv α ∧
    ∀ᶠ y in 𝓝 (1 : GA F S0 n), y.1.1 = 1 → ∀ z, α (y⁻¹ * z) = α z := by
  obtain ⟨as, a, J, ha, Jo, Jc, e⟩ := h
  have c2 : Continuous fun g : GA F S0 n => (g.1.2, g.2) := by fun_prop
  refine ⟨⟨?_, as, fun V hV => real_near hV, mat, fun g => lm (mat g - mat (1 : GA F S0 n)), 2 * n, 1, a,
    fun g => (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)).indicator 1 (g.1.2, g.2), mat_cont, by positivity, st_mat,
    fun g => lm_norm _, ha, fun g => ?_, fun y hy g => ?_⟩, ?_⟩
  · rw [funext e]
    exact (ha.continuous.comp mat_cont).mul
      ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp c2)
  · by_cases h : (g.1.2, g.2) ∈ (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) <;> simp [h]
  · have a1 : y.1.2 = 1 := congrArg (·.1.2) hy
    have a2 : y.2 = 1 := congrArg (·.2) hy
    rw [e]; congr 2; simp [a1, a2]
  · filter_upwards [(c2.tendsto' 1 1 rfl).eventually (Jo.mem_nhds J.one_mem)] with y hy h1 z
    rw [e, e]
    congr 1
    · simp [h1]
    · have : ((y⁻¹ * z).1.2, (y⁻¹ * z).2) = (y.1.2, y.2)⁻¹ * (z.1.2, z.2) := rfl
      rw [this]
      by_cases hx : (z.1.2, z.2) ∈ J
      · rw [Set.indicator_of_mem (J.mul_mem (J.inv_mem hy) hx), Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem (fun h => hx ((J.mul_mem_cancel_left (J.inv_mem hy)).1 h)),
          Set.indicator_of_notMem hx]
theorem convolution_rapid_decay_on_siegelSet (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) {φ α : GA F S0 n → ℂ} (hc : Continuous φ)
    (hΓ : ∀ γ ∈ ΓG S0 n, ∀ g, φ (γ * g) = φ g) (h0 : Cuspidal (ΓG S0 n) (𝒩G S0 n) φ) (hL : LocMod m φ)
    (hα : IsJointlySmoothTestFunction α) {Ω : Set (GA F S0 n)} (hΩ : IsΩ Ω) {t : ℝ} (ht : 0 < t) (j : MaximalParabolicIndex n) (N : ℕ) :
    ∃ B, ∀ g a, InSiegelSetWithMaxRoot Ω t g j a → ‖cv m.μ α φ g‖ * (1 + htA g) ^ N ≤ B := by
  have : NeZero n := ⟨by omega⟩
  have := m.haar
  obtain ⟨ν, E, q⟩ := inQ (F := F) (S0 := S0) j
  obtain ⟨j, j1, j2⟩ := j
  obtain ⟨c, rfl⟩ : ∃ c : Fin n, j = c + 1 := ⟨⟨j - 1, by omega⟩, by simp only; omega⟩
  have := locallyCompactSpace_closed_subgroup (isClosed_adelicRadicalSp (S0 := S0) (maximalParabolicWeight n (c + 1)))
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  obtain ⟨k1, k2⟩ := smoothKernel_of_symplecticTestFunction hα
  obtain ⟨S, hS, hSN, hred⟩ := reduce_N c (hK.image continuous_subtype_val) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (conj_unif hΩ.1 (conj_unif E4.isCompact_adelicMaximalCompact k2))
  obtain ⟨K2, hK2, H⟩ := core (μ := m.μ) k1 (MonoidHom.id _) continuous_id
  obtain ⟨C, r, hC⟩ := hL K2 hK2
  obtain ⟨B1, c1, B10, hB1⟩ := sieg_ht hΩ.1 (E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)) ht
  obtain ⟨J, hJ⟩ := exists_nat_ge (c1 * (|r| + N))
  obtain ⟨B, B0, H⟩ := H J
  obtain ⟨R0, hR0⟩ := (hΩ.1.prod hS).exists_bound_of_continuousOn (f := fun p => mat (p.1⁻¹ * p.2⁻¹ * p.1))
    (mat_cont.comp (by fun_prop)).continuousOn
  obtain ⟨R1, hR1⟩ := ((E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)).union E4.isCompact_adelicMaximalCompact.inv).exists_bound_of_continuousOn
    mat_cont.continuousOn
  set c2 := Real.exp (4 * n * |Real.log t| + |Real.log t|) * |R0| with hc2
  set c3 := 2 * n * (2 * n * (|R1| * c2) * |R1|) with hc3
  refine ⟨B * c3 ^ (J + 1) * |C| * B1 ^ (|r| + N) * t ^ (c1 * (|r| + N) - (J + 1 : ℕ)),
    fun g a ⟨ω, hω, τ, d, hd, k, hk, e, ha, hr⟩ => ?_⟩
  have ta : t ≤ a := (hr ⟨n, hn, le_rfl⟩).1.trans (hr ⟨n, hn, le_rfl⟩).2
  have ap := ht.trans_le ta
  have x1 : 1 ≤ 1 + htA g := by linarith [htA_pos g]
  refine arith ht ta x1 (e ▸ hB1 ω hω k hk τ d a hd hr) B0 (by positivity) (abs_nonneg _) (abs_nonneg _)
    (by push_cast; linarith) ((H φ hc g _ (by positivity) ((hC g).trans (ofReal_mono x1))).2 (ΓG S0 n) _ ν E
      {Y | Y.1 ∈ S} (c3 / a) q (by positivity) hΓ (h0 _ ⟨_, j1, j2, rfl⟩ ν E q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_)
  · show fiP _ = 1
    simp [finitePart_mul₂, finitePart_inv, (hSN _ hY).2]
  · have dvb : dv ((mA d)⁻¹ * (ω⁻¹ * Y.1⁻¹ * ω) * mA d) ≤ c2 / a := by
      refine (contract hd (conj_Ω hΩ hω (inv_mem Y.2)) fun x y hxy =>
        gap (j := ⟨c + 1, j1, j2⟩) ht hr ha hxy).trans ((mul_le_mul_of_nonneg_left
          ((hR0 (ω, Y.1) ⟨hω, hY⟩).trans (le_abs_self _)) (Real.exp_pos _).le).trans_eq ?_)
      rw [hc2, neg_sub, sub_sub_eq_add_sub, add_comm, Real.exp_sub, Real.exp_log ap]; ring
    rw [MonoidHom.id_apply, show (g⁻¹ * Y.1 * g)⁻¹ = k⁻¹ * ((mA d)⁻¹ * (ω⁻¹ * Y.1⁻¹ * ω) * mA d) * k by
      rw [e]; group]
    have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
    have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
    have : 0 ≤ dv ((mA d)⁻¹ * (ω⁻¹ * Y.1⁻¹ * ω) * mA d) := norm_nonneg _
    calc _ ≤ _ := dv_conj_le k _
      _ ≤ 2 * n * (2 * n * (|R1| * (c2 / a)) * |R1|) := by gcongr
      _ = _ := by rw [hc3]; ring
  · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
    refine ⟨⟨_, rationalEmbedding_mem_adelicUnipotentRadicalSp.2 h1⟩, mem_ΓG.2 ⟨η, rfl⟩, ⟨Y, (hSN Y h2).1⟩, h2, ⟨w, h4⟩,
      fun Y' hY' => Subtype.ext (fin_comm (hSN _ hY').2 h5), fun z => ?_, Subtype.ext h6⟩
    have h7 : (ω⁻¹ * w * ω).1.1 = 1 := by simp [h5]
    rw [MonoidHom.id_apply, show g⁻¹ * w * g = k⁻¹ * ((mA d)⁻¹ * ((ω⁻¹ * w * ω) * mA d)) * k by rw [e]; group,
      fin_comm (finitePart_levi_eq_one_of_isArchimedeanDiagonal hd) h7, inv_mul_cancel_left]
    exact h3 ω hω k hk (by simp [h5]) z
theorem symplectic_cuspForm_decay (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : SymplecticReductionTheory (F := F) S0 n) : SymplecticCuspidalDecay m := by
  intro φ α hc hΓ h0 hL hα N
  obtain ⟨Ω, t, hΩ, ht, hS⟩ := hs hn
  choose B hB using fun j => convolution_rapid_decay_on_siegelSet m hn hc hΓ h0 hL hα hΩ ht j N
  have : Finite (MaximalParabolicIndex n) := (Set.finite_Icc 1 n).to_subtype
  obtain ⟨B0, hB0⟩ := (Set.finite_range B).bddAbove
  refine ⟨B0, fun g => ?_⟩
  obtain ⟨γ, j, a, h⟩ := hS g
  have := (hB j _ a h).trans (hB0 ⟨j, rfl⟩)
  simp only [cv, mul_assoc, hΓ _ (mem_ΓG.2 ⟨γ, rfl⟩)] at this
  exact ⟨γ, this⟩
theorem l2Mod (m : SymplecticMeasureData F S0 n) : CuspidalL2LocallyModerate m := fun φ hφ Ω hΩ => by
  have := m.haar
  obtain ⟨C, r, h⟩ := tCount F S0 n Ω hΩ
  refine lintegral_local_le_height_pow_of_memL2 m.fd hφ.1 hφ.2.1 hφ.2.2.1 (ht := fun g => 1 + htA g)
    (fun g => le_add_of_nonneg_right (ht_nonneg _)) hΩ (C := C) (r := r) fun g x => ?_
  have e : {γ : ΓG S0 n | g⁻¹ * γ.1 * x ∈ Ω} = (fun γ => ⟨ιG S0 γ, mem_ΓG.2 ⟨γ, rfl⟩⟩) ''
      {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω} := by
    ext ⟨γ, hγ⟩
    obtain ⟨γ, rfl⟩ := mem_ΓG.1 hγ
    refine ⟨fun h => ⟨γ, h, rfl⟩, ?_⟩
    rintro ⟨γ', h, e⟩
    rw [← e]; exact h
  rw [e]
  exact ⟨(h g x).1.image _, le_trans (Nat.cast_le.2 (Set.ncard_image_le (h g x).1)) (h g x).2⟩
theorem testA' {α : GA F S0 n → ℂ} (h : IsAdelicTestFunction α) : IsJointlySmoothTestFunction α := by
  obtain ⟨a, J, ha, Jo, Jc, e⟩ := h
  choose b hb eb using fun w => (ha w).2
  refine ⟨?_, fun X => ∏ w, b w (X w), J, contDiff_prod fun w _ => (hb w).comp (contDiff_apply ℝ _ w), Jo, Jc,
    fun g => by simp only [e, eb]⟩
  have cK := ((isCompact_univ_pi fun w => (ha w).1).prod (Jc.image continuous_fst)).prod (Jc.image continuous_snd)
  refine HasCompactSupport.intro cK fun x hx => ?_
  by_contra h
  rw [e] at h
  have k2 := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)
  exact hx ⟨⟨fun w _ => subset_tsupport _
    (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) w (Finset.mem_univ _)), _, k2, rfl⟩, _, k2, rfl⟩
theorem bdd_of (m : SymplecticMeasureData F S0 n) (h : SymplecticCuspidalDecay m) {φ α : GA F S0 n → ℂ} (hc : Continuous φ)
    (hΓ : ∀ γ ∈ ΓG S0 n, ∀ g, φ (γ * g) = φ g) (h0 : Cuspidal (ΓG S0 n) (𝒩G S0 n) φ) (hL : LocMod m φ)
    (hα : IsJointlySmoothTestFunction α) : ∃ C, ∀ g, ‖∫ x, α x * φ (g * x) ∂m.μ‖ ≤ C :=
  let ⟨B, hB⟩ := h φ α hc hΓ h0 hL hα 0; ⟨B, fun g => by simpa using hB g⟩
theorem locMod_of (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) {φ : GA F S0 n → ℂ} (h : Moderate φ) : LocMod m φ := fun Ω hΩ => by
  have : NeZero n := ⟨by omega⟩
  have := m.haar
  obtain ⟨C, r, h⟩ := h
  obtain ⟨B, hB⟩ := htA_bdd hΩ
  set P := (2 * n : ℝ) ^ Fintype.card (InfinitePlace F)
  refine ⟨|C| * (1 + P * |B|) ^ |r| * (m.μ Ω).toReal, |r|, fun g => ?_⟩
  have g0 := htA_pos g
  refine (setLIntegral_mono' hΩ.measurableSet (g := fun _ => ENNReal.ofReal (|C| * (1 + P * |B|) ^ |r| *
    (1 + htA g) ^ |r|)) fun x hx => ?_).trans (le_of_eq ?_)
  · have x0 := htA_pos (g * x)
    rw [← ofReal_norm]
    refine ((ENNReal.ofReal_le_ofReal (h _)).trans (ofReal_mono (by linarith))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (abs_nonneg _)) (abs_nonneg _)
    have := (htA_mul g x).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hB x hx).trans (le_abs_self _)) g0.le) (by positivity))
    have : 0 ≤ P * |B| := by positivity
    nlinarith
  · rw [setLIntegral_const, mul_right_comm _ (m.μ Ω).toReal, ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hΩ.measure_lt_top.ne]
theorem inCuspBdd (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : SymplecticReductionTheory (F := F) S0 n) : InCuspBdd m :=
  fun φ α hc hΓ h0 hM hα => bdd_of m (symplectic_cuspForm_decay m hn hs) hc hΓ h0 (locMod_of m hn hM) (testA' hα)
theorem smoother_of {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} {μ : Measure H} [μ.IsHaarMeasure] {D : Set H}
    (h : ∀ U ∈ 𝓝 (1 : H), ∃ a : H → ℝ, Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧
      (∀ x, a x ≠ 0 → x ∈ U) ∧ ∀ φ ∈ C2 Γ 𝒩 μ D, ∃ C, ∀ g, ‖∫ x, (a x : ℂ) * φ (g * x) ∂μ‖ ≤ C) :
    Smoother Γ 𝒩 μ D := fun U hU => by
  obtain ⟨a, ac, as, a0, a1, aU, hb⟩ := h U hU
  have cp : 0 < ∫ x, a x ∂μ := ac.integral_pos_of_hasCompactSupport_nonneg_nonzero as a0 a1
  refine ⟨fun x => (∫ x, a x ∂μ)⁻¹ * a x, continuous_const.mul ac, as.mul_left, fun x hx =>
    aU x (right_ne_zero_of_mul hx), fun x => mul_nonneg (inv_pos.2 cp).le (a0 x),
    by rw [integral_const_mul, inv_mul_cancel₀ cp.ne'], fun φ hφ => ?_⟩
  obtain ⟨C, hC⟩ := hb φ hφ
  refine ⟨‖(((∫ x, a x ∂μ)⁻¹ : ℝ) : ℂ)‖ * C, fun g => ?_⟩
  simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)
theorem smG (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : SymplecticReductionTheory (F := F) S0 n) : SmG m := by
  have := m.haar
  refine smoother_of fun U hU => ?_
  obtain ⟨a, ta, ac, as, a0, a1, aV, -⟩ := WhittakerL2Bounds.bump_A hU
  exact ⟨a, ac, as, a0, a1, aV, fun φ hφ =>
    bdd_of m (symplectic_cuspForm_decay m hn hs) hφ.1 hφ.2.1 hφ.2.2.2 (l2Mod m φ hφ) (testA' ta)⟩
end LocalHarmonicAnalysis.CuspFormDecay
