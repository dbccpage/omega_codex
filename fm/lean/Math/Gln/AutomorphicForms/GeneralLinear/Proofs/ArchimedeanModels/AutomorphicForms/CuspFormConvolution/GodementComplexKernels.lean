import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.CuspFormConvolution.ComplexAdelicKernels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementComplexKernels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.SiegelSetDecayProof GeneralLinearForms.Proofs₂.RoundPart1 GeneralLinearForms.Proofs₂.GodementConvolutionBound GeneralLinearForms.Proofs₂.KernelConvolutionRules

theorem to_real {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (φ : BoundedContinuousFunction X ℂ) {C : ℝ} (C0 : 0 ≤ C) {x : ℂ} (h : ‖x‖ₑ ≤ ENNReal.ofReal C * ∫⁻ g, ‖φ g‖ₑ ∂μ) :
    ‖x‖ ≤ C * ∫ g, ‖φ g‖ ∂μ := by
  have fin : ∫⁻ g, ‖φ g‖ₑ ∂μ ≠ ⊤ := (φ.integrable μ).2.ne
  rw [integral_norm_eq_lintegral_enorm (φ.integrable μ).1, ← toReal_enorm, ← ENNReal.toReal_ofReal C0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) h

theorem main : ConverseTheoremPreliminaries.St_base → SmoothVectors₃.SiegelSetReduction → ConverseTheoremPreliminaries.IntegralOverTranslatedCompactBound → ConverseTheoremPreliminaries.SliceMeasureIntegration → GodementBoundForAdelicKernels := by
  intro hb hsie hcrd hslz k _ _ _ m M u₀ Kc m0 cKc
  have A := hb.bas k
  have L := hb.ln k
  have Cm := hb.cmp k m
  have fm := (hslz k m m0).1
  obtain ⟨K, c, cK, hK⟩ := hsie k m
  obtain ⟨-, mD, ⟨R, hR⟩, -⟩ := hb.sa k
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (1 : G k m)
  obtain ⟨C1, r, h1⟩ := hcrd k m (K * (W * Kc)) m0 (cK.mul (cW.mul cKc))
  obtain ⟨N₀, E, N0, E0, hgeo⟩ := geo A L Cm cK M hR
  have d0 : 0 < Module.finrank ℚ k := Module.finrank_pos
  generalize hP : ⌈|r|⌉₊ * m * Module.finrank ℚ k = P
  refine ⟨P, fun α ker => ?_⟩
  have sa := cpt cKc ker.sup
  obtain ⟨Cd, δ, δ0, hd⟩ := ker.dif
  obtain ⟨C0, hC0⟩ := sa.exists_bound_of_continuous ker.cont
  have hd0 : ∀ (u : GL (Fin m) (EE k)) y, ‖u.val - 1‖ ≤ 1 →
      ‖∑ j ∈ Finset.range (0 + 1), (-1 : ℂ) ^ j * ((0 : ℕ).choose j : ℂ) * α ((jE u ^ j)⁻¹ * y)‖ ≤ C0 * ‖u.val - 1‖ ^ 0 := fun u y _ => by
    simpa using hC0 y
  have hU : {z : G k m | ∀ j ≤ P, z ^ j ∈ W} ∈ 𝓝 1 := by
    have : {z : G k m | ∀ j ≤ P, z ^ j ∈ W} = ⋂ j ∈ Finset.range (P + 1), (fun z => z ^ j) ⁻¹' W := by
      ext; simp
    rw [this, Filter.biInter_finset_mem]
    exact fun j _ => (continuous_pow j).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨ε, M', ε0, -, hε⟩ := Cm.nhd' _ hU
  obtain ⟨G0, G00, hG0⟩ := exG E c (Module.finrank ℚ k) (min δ ε) (Nat.cast_pos.2 d0) E0 (lt_min δ0 ε0)
  have step : ∀ (P : ℕ) (Cd δ : ℝ), (∀ (u : GL (Fin m) (EE k)) y, ‖u.val - 1‖ ≤ δ →
      ‖∑ j ∈ Finset.range (P + 1), (-1 : ℂ) ^ j * (P.choose j : ℂ) * α ((jE u ^ j)⁻¹ * y)‖ ≤ Cd * ‖u.val - 1‖ ^ P) →
      ∀ F : G k m → ℂ, Continuous F → IsCuspidalFunction₂ F → (∀ x g, ‖F (blockScalarDiagonal m (zr k x) * g)‖ₑ = ‖F g‖ₑ) →
      ∀ (x : Fin m → ℝ) (B : ℝ), 0 ≤ B → (∀ i j, x i - x j ≤ B) → ∀ κ ∈ K,
      ∀ u : GL (Fin m) (EE k), ‖u.val - 1‖ ≤ δ → (∀ j ≤ P, (jE u : G k m) ^ j ∈ W) →
      ‖∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * cvC α F ((dg fun i => zr k (x i)) * κ * jE u ^ j)‖ₑ ≤
        ENNReal.ofReal (|Cd| * ‖u.val - 1‖ ^ P * (|C1| * Real.exp (|r| * B))) * ∫⁻ g, ‖F g‖ₑ ∂mu0 k m := by
    intro P Cd δ hd F cF cu zi x B B0 hx κ κ1 u hu hz
    refine (core ker.cont cKc ker.sup cF cK cW _ κ (jE u) κ1 P hz (c := |Cd| * ‖u.val - 1‖ ^ P) fun y =>
      (hd u y hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))).trans ?_
    rw [ENNReal.ofReal_mul (p := |Cd| * ‖u.val - 1‖ ^ P) (by positivity), mul_assoc]
    gcongr
    refine (h1 x B B0 hx (fun g => ‖F g‖ₑ) (continuous_enorm.comp cF).measurable (fun γ g q => congrArg _ (cu.1 γ g q))
      zi).trans ?_
    gcongr
    · exact le_abs_self _
    · exact le_abs_self _
  refine ⟨|C0| * (|C1| * Real.exp (|r| * (m * G0 + c))) + |Cd| * (E * Real.exp (2 * c / Module.finrank ℚ k)) ^ P *
    (|C1| * Real.exp (|r| * c)), fun φ wu g => to_real _ φ (by positivity) ?_⟩
  obtain ⟨cu, lvF, hz⟩ := wu
  generalize hF : (φ : G k m → ℂ) = F at cu lvF hz ⊢
  have cF : Continuous F := hF ▸ φ.continuous
  have zi : ∀ x g, ‖F (blockScalarDiagonal m (zr k x) * g)‖ₑ = ‖F g‖ₑ := fun x g => by
    rw [hz, enorm_mul, ← ofReal_norm, show -((u₀ : ℂ) * x) * I = ((-(u₀ * x) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    simp
  have cφ := continuous_complexConvolution ker.cont sa cF
  have lev := p_lev Cm ker.fin lvF
  have cuφ := cuspidal_complexConvolution hb ker.cont sa cF cu
  have iv := fun γ g => cuφ.1 γ g ((hb.mat k _).z0 γ).2.2.2.2.1
  obtain ⟨γ, x, x1, κ1⟩ := hK g
  generalize hκ : (dg fun i => zr k (x i))⁻¹ * (rat γ * g) = κ at κ1
  rw [← iv γ g, inv_mul_eq_iff_eq_mul.1 hκ]
  have c0 : 0 ≤ c := by linarith [x1 ⟨0, m0⟩ ⟨0, m0⟩ le_rfl]
  by_cases hB : ∀ i j, x i - x j ≤ m * G0 + c
  · have := step 0 C0 1 hd0 F cF cu zi x _ (by positivity) hB κ κ1 1 (by simp)
      (fun j _ => by simpa using mem_of_mem_nhds hW)
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul] at this
    refine this.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by
    by_contra e
    obtain rfl : m = 1 := by omega
    exact hB fun i j => by rw [Subsingleton.elim i j, sub_self]; positivity⟩
  obtain ⟨i, hi⟩ := gap' x x1
  generalize hG : x i.castSucc - x i.succ = Gp at hi
  have G1 : G0 < Gp := by
    by_contra e
    refine hB fun a b => (hi a b).trans ?_
    gcongr
    exact max_le (not_lt.1 e) G00
  rw [max_eq_left (G00.trans G1.le)] at hi
  have V := hb.avg k (Blk (m + 2) (i + 1))
  rw [← avg_dif V cφ iv (cuφ.2 (i + 1) i.val.succ_pos (by omega) _) N0 P]
  refine avg_le V mD fun y hy => ?_
  obtain ⟨u, hu, hw⟩ := hgeo κ κ1 x (i + 1) (2 * c - Gp) (fun p => by
    linarith [x1 p.1.1 i.castSucc (Nat.lt_succ_iff.1 p.2.1), x1 i.succ p.1.2 p.2.2]) y hy
  simp only [hw _ lev]
  have hu' := hu.trans (hG0 Gp G1.le)
  refine (step P Cd δ hd F cF cu zi x _ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (G00.trans G1.le)) c0) hi κ κ1 u (hu'.trans (min_le_left _ _)) (hε (jE u)
    ⟨by rw [(Cm.jE u).1]; exact hu'.trans (min_le_right _ _), fun v e => (e trivial).elim, fun v => by
      rw [(Cm.jE u).2 v]; exact ⟨one_mem _, fun a b => by simp⟩⟩)).trans ?_
  gcongr
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have rb := real_bd (c := c) (m := m + 2) d0 E0 (G00.trans G1.le) (Nat.le_ceil |r|)
  rw [hP] at rb
  calc |Cd| * ‖u.val - 1‖ ^ P * (|C1| * Real.exp (|r| * (((m + 2 : ℕ) : ℝ) * Gp + c)))
      ≤ |Cd| * (E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k)) ^ P * (|C1| * Real.exp (|r| * (((m + 2 : ℕ) : ℝ) * Gp + c))) := by
        gcongr
    _ = |Cd| * |C1| * ((E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k)) ^ P * Real.exp (|r| * (((m + 2 : ℕ) : ℝ) * Gp + c))) := by ring
    _ ≤ |Cd| * |C1| * ((E * Real.exp (2 * c / Module.finrank ℚ k)) ^ P * Real.exp (|r| * c)) := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.GodementComplexKernels
