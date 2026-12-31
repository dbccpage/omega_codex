import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.CoefficientsBySections
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Convergence
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.BlockContinuation
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.SchurComplement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerInjectivity
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HeightIntegrability
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.C
open UnitaryWhittaker UnitaryWhittaker.BlockParameterCone AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.ArchimedeanHeightBounds UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000
theorem cuspFormFamilyExists_of_hypotheses : RankinSelbergTheory.ArchimedeanComponentProperty → KirillovOperatorKernel → CuspFunctionWhittakerInjectivity → JacquetIntegralConeConvergence → PrincipalSeriesKirillovFaithful → JacquetGindikinKarpelevichOpenCone → BlockJacquetIntegralOfParity → NzB → CuspFormFamilyExists := by
  intro hMS hK hC hJP hIP h0 hB hNz K _ _ m ρ lN ν hm hu hlN hν
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have := hν
  have := hlN
  obtain ⟨e, l, k, c, MR, MC, hBD, descentField1, hpar0, hPR, hPC, hR, hCc⟩ := BlockParameterFamily.params' hMS ρ hm hu
  have hpar : ∀ v (i j : Fin (n + 1)), 0 < k v i → j.val = i.val + 1 → (e v i + e v j + k v i + 1) % 2 = 0 := hpar0
  obtain ⟨c₁, v₀, hbp, hsv, -, hJv⟩ := hNz K (n + 1) lN e l k hlN hBD hpar
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, Jac lN v₀ g₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hJv (funext h)
  obtain ⟨C, hCb⟩ := jac_bd h0 lN hbp
  have hn : 0 < ‖Jac lN v₀ g₀‖ := norm_pos_iff.2 hg₀
  obtain ⟨P, hP⟩ : ∃ P, P = phI (bp k c₁) g₀ := ⟨_, rfl⟩
  have P0 : 0 ≤ P := hP ▸ phI_nonneg _ _
  have D0 : 0 < 2 * (|C| * P + 1) := by positivity
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = ‖Jac lN v₀ g₀‖ / (2 * (|C| * P + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := hεd ▸ div_pos hn D0
  have small : C * ε * phI (bp k c₁) g₀ < ‖Jac lN v₀ g₀‖ := by
    have e1 : ‖Jac lN v₀ g₀‖ = 2 * (ε * (|C| * P)) + 2 * ε := by
      rw [hεd]; field_simp
    have e2 : ε * (C * P) ≤ ε * (|C| * P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) P0) hε.le
    have e3 : 0 ≤ ε * (|C| * P) := by positivity
    rw [← hP, e1, show C * ε * P = ε * (C * P) by ring]
    linarith
  obtain ⟨φ, f, a, w, Wv, M, hφ, hf, ha, hwc, hw0, hfac, hW1, hrep, hMf, hblk, hcl, hη⟩ :=
    coefBlk (ν := ν) (k := k) (π := ρ) (e := e) (u := (bp k c).1) (l := l) (z := (bp k c).2)
      (fun w => ⟨(hR w).1, (hR w).2.1, (hR w).2.2.1⟩) hCc (fun w => (hR w).2.2.2) n.succ_pos hu hsv.1 hε
  have hf' : Sect e l (bp k c) f := hf
  have hne : Jac lN (ArchimedeanWhittakerTheory.Coef.sm ν a v₀) g₀ ≠ 0 := near_ne hCb (ArchimedeanWhittakerTheory.Coef.section_smoothing ν hsv ha) hsv hcl small
  obtain ⟨Fk, kr, F₀, C₀, hkm, hkd, hkW, hF₀c, hwe⟩ := rep' (π := ρ) hK hC hν hφ ha hwc hw0 hW1 hrep hMf hη
  obtain ⟨B0, hB0⟩ := F0_bd hF₀c
  obtain ⟨Kb, hKb⟩ := exists_ht_kI_bound (K := K) (m := n + 1)
  obtain ⟨g₂, hg₂⟩ : ∃ g, w g ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  have hw' : ∫ x, kr g₂ x * cF F₀ f x ∂ν ≠ 0 := fun z => hg₂ (by rw [hwe, z, mul_zero])
  obtain ⟨d₁, hd₁⟩ := hJP K (n + 1) lN hlN
  obtain ⟨d₂, hd₂⟩ := hIP K n lN hlN
  have dJ : ∀ μ, Cone (max d₁ d₂) μ → ∀ f', Sect (K := K) e l μ f' → Continuous (Jac lN f') ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f') ∧
      ∃ (C : ℝ) (r : ℕ), ∀ g, Integrable (fun u : ArchUnipotent K (n + 1) => f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)) lN ∧
        ∫ u, ‖f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)‖ ∂lN ≤ C * ht g ^ r :=
    fun μ h f' s => hd₁ e l μ f' (cone_mono h (le_max_left _ _)) s
  have dP : ∀ μ, Cone (max d₁ d₂) μ → ∀ f', Sect (K := K) e l μ f' → (∀ h, Jac lN f' (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f' = 0 :=
    fun μ h f' s => hd₂ e l μ f' (cone_mono h (le_max_right _ _)) s
  obtain ⟨c₂, -, hbp₂, g₁, hJ₁⟩ := nz hB hlN hBD hf' hsv hbp hkm hkd ha hkW hF₀c
    ⟨max d₁ d₂, fun μ h => ⟨dJ μ h, dP μ h⟩⟩ hne hw'
  obtain ⟨b, tb, hb⟩ := ex_b (ν := ν) hwc hg₂
  have aF : Fa (Fl f (bp k c)) := fa_section_mul_Ph hf'
  obtain ⟨W0, hW0⟩ : ∃ W0 : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ, W0 = fun μ g => C₀ * ∫ x, kr g x * cF F₀ (Fl f (bp k c) μ) x ∂ν := ⟨_, rfl⟩
  have hol : ∀ g, Differentiable ℂ fun μ => W0 μ g := fun g => by
    rw [hW0]; exact (w_hol hkm hkd aF.hol aF.c1 aF.bd hF₀c hB0 hKb g).const_mul C₀
  have hme : ∀ μ, Measurable (W0 μ) := fun μ => by
    obtain ⟨C', r, hr⟩ := aF.b1 μ
    rw [hW0]
    exact (w_meas hkm (continuous_extendedFunction hF₀c hB0 hKb (aF.c1 μ) hr)).const_mul C₀
  have hbd : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N := fun R => by
    obtain ⟨C', N, h⟩ := w_bd hkd aF.bd hB0 hKb R
    refine ⟨‖C₀‖ * C', N, fun μ hμ g => ?_⟩
    rw [hW0, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h μ hμ g) (norm_nonneg _)
  have deep : ∃ d : ℝ, ∀ μ, Cone d μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f (bp k c) μ) g :=
    ⟨max d₁ d₂, fun μ h => by
      obtain ⟨C', r, hr⟩ := aF.b1 μ
      obtain ⟨t, ht⟩ := deep_t (f := Fl f (bp k c) μ) hkm hkd ha hkW hF₀c hB0 hKb (dJ μ h) (dP μ h) (sect_mul_Ph hf' μ) hr
      exact ⟨C₀ * t, fun g => by rw [hW0]; simp only; rw [ht g, mul_assoc]; rfl⟩⟩
  have WFc := wf_core (lN := lN) (ν := ν) h0 hJP hB hBD hpar hf' hblk ha tb hol hme hbd deep hbp₂ (g₁ := g₁) hJ₁
  have e0 : W0 (bp k c) = w := funext fun g => by
    have : Fl f (bp k c) (bp k c) = f := funext fun x => by simp [Fl, HolomorphicParameterIntegrals.archimedeanIwasawaPower_zero]
    rw [hW0]
    simp only
    rw [this, hwe]
  refine ⟨e, l, k, _, c, hBD, WFc, hpar0, hPR, hPC, descentField1, ⟨fun v => ⟨MR v, (hR v).1, (hR v).2.1, (hR v).2.2.1⟩,
    fun v => ⟨MC v, (hCc v).1, (hCc v).2.1, (hCc v).2.2⟩⟩, fun z => ?_, ?_⟩
  · have := congrFun z g₂
    rw [e0] at this
    exact hb this
  · simp only [e0]
    exact RankinSelbergArchimedeanGL2.fac_op hu hfac (S1.goodOp_convolution tb)
theorem cuspFormFamilyExists_holds : CuspFormFamilyExists := cuspFormFamilyExists_of_hypotheses RankinSelbergTheory.Main.ms ArchimedeanWhittakerTheory.Ker.kerT ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.injC ArchimedeanWhittakerTheory.Jac.jacquetIntegral_converges_in_cone ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.jacquetIntegral_injective UnitaryWhittaker.jac0_holds UnitaryWhittaker.jacquetIntegral_block UnitaryWhittaker.nzb
end CyclicBaseChange.C
