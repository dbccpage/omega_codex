import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
section
namespace ArchimedeanWhittakerTheory
open GodementSections
def FunctionalEquationsOfLocalGodement : Prop := IwasawaMeasureFormula → WhB → GaugeIntegrability₂ → GodementStepPreservesGauge → GodementTranslationProperty → GodementEqJacquetIntegral → ApI → ArchimedeanLocalFunctionalEquation → ExistsCharacterFamilies → GindikinKarpelevichOpenCone₂ → R.FEs
end ArchimedeanWhittakerTheory
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
open LocalHarmonicAnalysis.Lr (gM gB)
def PT {K : Type} [Field K] [NumberField K] (m : ℕ) (C : GodementSections.CF ℝ) (D : GodementSections.CF ℂ) (i : RP K → ℕ → C.I) (μ : RP K → ℕ → ℂ)
    (j : CP K → ℕ → D.I) (z : CP K → ℕ → ℂ) : Set (ArchimedeanGL₃ K m → ℂ) := {P | ∃ (Φ : RP K → GodementSections.Tw ℝ) (Ψ : CP K → GodementSections.Tw ℂ) (x : ArchimedeanGL₃ K m),
  P = fun g => (∏ w, GodementSections.IteratedGodementSection C (Φ w) (i w) (μ w) m (g.1 w * x.1 w)) * ∏ w, GodementSections.IteratedGodementSection D (Ψ w) (j w) (z w) m (g.2 w * x.2 w)}
def Dens : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (C : GodementSections.CF ℝ) (D : GodementSections.CF ℂ) (i : RP K → ℕ → C.I) (μ : RP K → ℕ → ℂ)
  (j : CP K → ℕ → D.I) (z : CP K → ℕ → ℂ) (F : ArchimedeanGL₃ K m → ℂ), (∀ w, GodementSections.Sh (μ w) m) → (∀ w, GodementSections.Sh (z w) m) → Continuous F →
  (∀ (g : ArchimedeanGL₃ K m) w, GodementSections.IsLowerBorelSection (fun a : Fin m => C.ch (i w a) (μ w a)) fun y => F (Function.update g.1 w y, g.2)) →
  (∀ (g : ArchimedeanGL₃ K m) w, GodementSections.IsLowerBorelSection (fun a : Fin m => D.ch (j w a) (z w a)) fun y => F (g.1, Function.update g.2 w y)) →
  ∀ ε > (0 : ℝ), ∃ F₀ ∈ Submodule.span ℂ (PT m C D i μ j z), ∀ κ, ‖F (kI κ) - F₀ (kI κ)‖ ≤ ε
def Dec : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (ν : Measure (ArchimedeanGL₃ K m)) a (b : Bool) (c : Par K m) (N : ℕ),
  ν.IsHaarMeasure → (glL (RP K) (CP K) m).Test a → ∃ C : ℝ, ∀ W (M : ℝ), Continuous W → IsArchimedeanUnipotentEquivariant b W → (∀ g, ‖W g‖ ≤ M * phI c g) →
    ∀ g, ‖RightConvolution₃ ν (fun x => a (rI x)) W g‖ * simpleRootProduct g ^ N ≤ C * M * phI c g
def Meas : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ν : Measure (ArchimedeanGL₃ K n)), IsSec ν → ∃ c : ℂ,
  ∀ (F : RP K → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ) (F' : CP K → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ),
    (∀ w, Continuous (F w) ∧ ∀ u, SymplecticTransfer.UniT u → ∀ g, F w (u * g) = F w g) →
    (∀ w, Continuous (F' w) ∧ ∀ u, SymplecticTransfer.UniT u → ∀ g, F' w (u * g) = F' w g) →
    ∫ g, (∏ w, F w (g.1 w)) * ∏ w, F' w (g.2 w) ∂ν = c * ((∏ w, ∫ g, F w g ∂GodementSections.νS ℝ n) * ∏ w, ∫ g, F' w g ∂GodementSections.νS ℂ n) ∧
    ((∀ w, Integrable (F w) (GodementSections.νS ℝ n)) → (∀ w, Integrable (F' w) (GodementSections.νS ℂ n)) →
      Integrable (fun g => (∏ w, F w (g.1 w)) * ∏ w, F' w (g.2 w)) ν)
def GodementUniformMajorant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : GodementSections.CF 𝕜) (n : ℕ) Φ i μ Φ' i' μ' (s : ℂ) (S : Set (LocalHarmonicAnalysis.Lr.G 𝕜 (n + 1))), 0 < n →
  IsCompact S → (∀ a < n + 1, ∀ b < n, 0 < (s + μ a + μ' b).re ∧ (s + μ a + μ' b).re < 1) →
  let W := GodementSections.GodementTower C true Φ i μ (n + 1)
  let w := GodementSections.GodementTower C false Φ' i' μ' n
  Continuous W ∧ GodementSections.IsUnipotentEquivariant true W ∧ Continuous w ∧ GodementSections.IsUnipotentEquivariant false w ∧
  ∃ H : LocalHarmonicAnalysis.Lr.G 𝕜 n → ℝ, Continuous H ∧ (∀ u, SymplecticTransfer.UniT u → ∀ g, H (u * g) = H g) ∧ Integrable H (GodementSections.νS 𝕜 n) ∧ ∀ x ∈ S, ∀ h,
    ‖SymplecticTransfer.rt x W (GodementSections.em h) * w h * GodementSections.ab (GodementSections.dt h) (s - 1 / 2)‖ ≤ H h ∧
    ‖GodementSections.contragredientWhittaker (SymplecticTransfer.rt x W) (GodementSections.em h) * GodementSections.contragredientWhittaker w h * GodementSections.ab (GodementSections.dt h) (1 - s - 1 / 2)‖ ≤ H h
def GodementTranslateDensityOfJacquet : Prop := GodementSections.ApI → GodementSections.GodementEqJacquetIntegral → Dens
def MeasureComparisonOfIwasawa : Prop := GodementSections.IwasawaMeasureFormula → Meas
def GodementMajorantOfWhittakerBound : Prop := GodementSections.WhB → GodementSections.GaugeIntegrability₂ → GodementSections.GodementStepPreservesGauge → GodementSections.GodementTranslationProperty → GodementUniformMajorant
def FunctionalEquationsOfGodementDensity : Prop := Dens → Dec → Meas → GodementUniformMajorant → JacquetGindikinKarpelevichOpenCone → Conv → GodementSections.GodementTranslationProperty → GodementSections.GodementEqJacquetIntegral → GodementSections.ArchimedeanLocalFunctionalEquation → GodementSections.ExistsCharacterFamilies → FEs
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSectionDensity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.GodementSections
open LocalHarmonicAnalysis.Lr (gM gB G MaximalCompactGL hm isProbabilityMeasure_hm)

variable {𝕜 : Type} [RCLike 𝕜]

theorem continuous_iteratedGodementSection (hJ : GodementEqJacquetIntegral) (C : CF 𝕜) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (n : ℕ) (hs : Sh μ n) :
    Continuous (IteratedGodementSection C Φ i μ n) := (hJ 𝕜 C true Φ i μ n hs).1.1

theorem unif {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {n : ℕ} (f : Y → G 𝕜 n → ℂ)
    (hf : Continuous (Function.uncurry f)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 (1 : G 𝕜 n), ∀ y, ∀ k : MaximalCompactGL 𝕜 n, ‖f y (u⁻¹ * k) - f y k‖ ≤ δ := by
  have hc : Continuous fun p : G 𝕜 n × (Y × MaximalCompactGL 𝕜 n) =>
      f p.2.1 (p.1⁻¹ * p.2.2.1) - f p.2.1 p.2.2.1 := by
    refine Continuous.sub (hf.comp (f := fun p : G 𝕜 n × (Y × MaximalCompactGL 𝕜 n) => (p.2.1, p.1⁻¹ * p.2.2.1)) ?_)
      (hf.comp (f := fun p : G 𝕜 n × (Y × MaximalCompactGL 𝕜 n) => (p.2.1, p.2.2.1)) ?_)
    · exact (continuous_snd.fst).prodMk ((continuous_fst.inv).mul (continuous_subtype_val.comp continuous_snd.snd))
    · exact (continuous_snd.fst).prodMk (continuous_subtype_val.comp continuous_snd.snd)
  have := (isCompact_univ (X := Y × MaximalCompactGL 𝕜 n)).eventually_forall_of_forall_eventually
    (x₀ := (1 : G 𝕜 n)) (P := fun u q => ‖f q.1 (u⁻¹ * q.2.1) - f q.1 q.2.1‖ ≤ δ) (fun q _ => by
      have h0 : Tendsto (fun p : G 𝕜 n × (Y × MaximalCompactGL 𝕜 n) => f p.2.1 (p.1⁻¹ * p.2.2.1) - f p.2.1 p.2.2.1)
          (𝓝 ((1 : G 𝕜 n), q)) (𝓝 0) := by
        have := hc.tendsto ((1 : G 𝕜 n), q)
        simpa using this
      have h1 := h0.norm.eventually (Iic_mem_nhds (a := δ) (b := ‖(0 : ℂ)‖) (by simpa using hδ))
      exact h1)
  filter_upwards [this] with u hu y k using hu (y, k) (mem_univ _)

theorem core (hA : ApI) (hJ : GodementEqJacquetIntegral) (C : CF 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (n : ℕ) (hs : Sh μ n)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (L : Submodule ℂ C(Y, ℂ)) (hL : IsClosed (L : Set C(Y, ℂ)))
    (c : Y → MaximalCompactGL 𝕜 n) (hc : Continuous c) (f : Y → G 𝕜 n → ℂ) (hf : Continuous (Function.uncurry f))
    (hl : ∀ y, IsLowerBorelSection (fun a : Fin n => C.ch (i a) (μ a)) (f y)) (τ : C(Y, ℂ))
    (hg : ∀ (Φ : Tw 𝕜) (k₀ : MaximalCompactGL 𝕜 n) (h : C(Y, ℂ)),
      (∀ y, h y = f y k₀ * IteratedGodementSection C Φ i μ n ((c y).1 * k₀.1⁻¹) * τ y) → h ∈ L)
    (h : C(Y, ℂ)) (hh : ∀ y, h y = f y (c y) * τ y) : h ∈ L := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  obtain ⟨B, hB⟩ := hA 𝕜 C i μ n hs
  rw [← SetLike.mem_coe, ← hL.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set M := ‖τ‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  set δ := ε / (2 * ((|B| + 1) * (M + 1))) with hδd
  have hden : 0 < 2 * ((|B| + 1) * (M + 1)) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨Φ, -, hΦ⟩ := hB _ (unif f hf hδ)
  have hG := continuous_iteratedGodementSection hJ C Φ i μ n hs
  let E₀ : C(MaximalCompactGL 𝕜 n × Y, ℂ) := ⟨fun p => f p.2 p.1.1 * IteratedGodementSection C Φ i μ n ((c p.2).1 * p.1.1⁻¹) * τ p.2, by
    refine Continuous.mul (Continuous.mul ?_ ?_) (τ.continuous.comp continuous_snd)
    · exact hf.comp (f := fun p : MaximalCompactGL 𝕜 n × Y => (p.2, p.1.1))
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    · exact hG.comp ((continuous_subtype_val.comp (hc.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst).inv)⟩
  let E : C(MaximalCompactGL 𝕜 n, C(Y, ℂ)) := E₀.curry
  have hE : ∀ k y, E k y = f y k.1 * IteratedGodementSection C Φ i μ n ((c y).1 * k.1⁻¹) * τ y := fun k y => rfl
  have hint : Integrable E (hm (MaximalCompactGL 𝕜 n)) :=
    E.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : (∫ k, E k ∂hm (MaximalCompactGL 𝕜 n)) ∈ L := by
    have hconv : Convex ℝ (L : Set C(Y, ℂ)) := (L.restrictScalars ℝ).convex
    exact hconv.integral_mem hL (Eventually.of_forall fun k => hg Φ k (E k) (hE k)) hint
  refine ⟨_, hb, ?_⟩
  have hev : ∀ y, (∫ k, E k ∂hm (MaximalCompactGL 𝕜 n)) y = ∫ k, E k y ∂hm (MaximalCompactGL 𝕜 n) := fun y =>
    ((ContinuousMap.evalCLM ℂ y).integral_comp_comm hint).symm
  have hbd : ∀ y, ‖(h - ∫ k, E k ∂hm (MaximalCompactGL 𝕜 n)) y‖ ≤ ε / 2 := by
    intro y
    have h1 := hΦ (f y) δ (hl y) (fun u hu k => hu y k) (c y)
    have h2 : (∫ k, E k y ∂hm (MaximalCompactGL 𝕜 n)) =
        (∫ k₀ : MaximalCompactGL 𝕜 n, f y k₀ * IteratedGodementSection C Φ i μ n ((c y).1 * k₀.1⁻¹) ∂hm _) * τ y := by
      rw [← integral_mul_const]; rfl
    have h3 : (h - ∫ k, E k ∂hm (MaximalCompactGL 𝕜 n)) y =
        -((∫ k₀ : MaximalCompactGL 𝕜 n, f y k₀ * IteratedGodementSection C Φ i μ n ((c y).1 * k₀.1⁻¹) ∂hm _) - f y (c y)) * τ y := by
      rw [ContinuousMap.sub_apply, hev, h2, hh]; ring
    rw [h3, norm_mul, norm_neg]
    have h4 : ‖τ y‖ ≤ M := τ.norm_coe_le_norm y
    calc _ ≤ (|B| + 1) * δ * (M + 1) := by
          refine mul_le_mul (h1.trans ?_) (h4.trans (by linarith)) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) hδ.le
      _ = ε / 2 := by rw [hδd]; field_simp
  have : ‖h - ∫ k, E k ∂hm (MaximalCompactGL 𝕜 n)‖ ≤ ε / 2 := (ContinuousMap.norm_le _ (by positivity)).2 hbd
  rw [dist_eq_norm]; linarith
end ArchimedeanWhittakerTheory.GodementSectionDensity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSectionDensity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open LocalHarmonicAnalysis.Lr (gM gB G MaximalCompactGL hm isProbabilityMeasure_hm)

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def UniformLimitSubmodule (A : Submodule ℂ (ArchimedeanGL₃ K m → ℂ)) : Submodule ℂ C(ArchimedeanMaximalCompact K m, ℂ) where
  carrier := {h | ∀ ε > (0 : ℝ), ∃ F₀ ∈ A, ∀ κ, ‖h κ - F₀ (kI κ)‖ ≤ ε}
  add_mem' := by
    intro a b ha hb ε hε
    obtain ⟨F, hF, h1⟩ := ha (ε / 2) (by positivity)
    obtain ⟨F', hF', h2⟩ := hb (ε / 2) (by positivity)
    refine ⟨F + F', A.add_mem hF hF', fun κ => ?_⟩
    have : (a + b) κ - (F + F') (kI κ) = (a κ - F (kI κ)) + (b κ - F' (kI κ)) := by
      simp only [ContinuousMap.add_apply, Pi.add_apply]; ring
    rw [this]; exact (norm_add_le _ _).trans (by linarith [h1 κ, h2 κ])
  zero_mem' := fun ε hε => ⟨0, A.zero_mem, fun κ => by simpa using hε.le⟩
  smul_mem' := by
    intro c a ha ε hε
    obtain ⟨F, hF, h1⟩ := ha (ε / (‖c‖ + 1)) (by positivity)
    refine ⟨c • F, A.smul_mem c hF, fun κ => ?_⟩
    have : (c • a) κ - (c • F) (kI κ) = c * (a κ - F (kI κ)) := by
      simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, norm_mul]
    calc _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1)) :=
          mul_le_mul (by linarith [norm_nonneg c]) (h1 κ) (norm_nonneg _) (by positivity)
      _ = ε := by field_simp

theorem Lc_closed (A : Submodule ℂ (ArchimedeanGL₃ K m → ℂ)) : IsClosed (UniformLimitSubmodule A : Set C(ArchimedeanMaximalCompact K m, ℂ)) := by
  refine isClosed_of_closure_subset fun h hh ε hε => ?_
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hh (ε / 2) (by positivity)
  obtain ⟨F, hF, h1⟩ := hb (ε / 2) (by positivity)
  refine ⟨F, hF, fun κ => ?_⟩
  have h2 : ‖h κ - b κ‖ ≤ ε / 2 := by
    have := (h - b).norm_coe_le_norm κ
    rw [dist_eq_norm] at hd
    rw [ContinuousMap.sub_apply] at this
    linarith
  calc ‖h κ - F (kI κ)‖ = ‖(h κ - b κ) + (b κ - F (kI κ))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε := by linarith [h1 κ]

theorem continuous_archimedeanMaximalCompact_inclusion : Continuous (kI : ArchimedeanMaximalCompact K m → ArchimedeanGL₃ K m) :=
  (continuous_pi fun w => continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)).prodMk
    (continuous_pi fun w => continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd))

section
variable (C : CF ℝ) (D : CF ℂ) (i : RP K → ℕ → C.I) (μ : RP K → ℕ → ℂ) (j : CP K → ℕ → D.I) (z : CP K → ℕ → ℂ)

def prodTranslatesOutsidePlaces (Φ : RP K → Tw ℝ) (Ψ : CP K → Tw ℂ) (x : ArchimedeanGL₃ K m) (S : Finset (RP K)) (T : Finset (CP K)) (g : ArchimedeanGL₃ K m) : ℂ :=
  (∏ w ∈ Sᶜ, IteratedGodementSection C (Φ w) (i w) (μ w) m (g.1 w * x.1 w)) * ∏ w ∈ Tᶜ, IteratedGodementSection D (Ψ w) (j w) (z w) m (g.2 w * x.2 w)

theorem tau_cont (hJ : GodementEqJacquetIntegral) (hμ : ∀ w, Sh (μ w) m) (hz : ∀ w, Sh (z w) m) (Φ : RP K → Tw ℝ) (Ψ : CP K → Tw ℂ)
    (x : ArchimedeanGL₃ K m) (S : Finset (RP K)) (T : Finset (CP K)) : Continuous (prodTranslatesOutsidePlaces (m := m) C D i μ j z Φ Ψ x S T) := by
  refine Continuous.mul (continuous_finsetProd _ fun w _ => ?_) (continuous_finsetProd _ fun w _ => ?_)
  · exact (continuous_iteratedGodementSection hJ C (Φ w) (i w) (μ w) m (hμ w)).comp
      (((continuous_apply w).comp continuous_fst).mul continuous_const)
  · exact (continuous_iteratedGodementSection hJ D (Ψ w) (j w) (z w) m (hz w)).comp
      (((continuous_apply w).comp continuous_snd).mul continuous_const)

theorem tau_splitR (Φ : RP K → Tw ℝ) (Ψ : CP K → Tw ℂ) (x : ArchimedeanGL₃ K m) {S : Finset (RP K)} (T : Finset (CP K))
    {v : RP K} (hv : v ∉ S) (Φv : Tw ℝ) (y : G ℝ m) (g : ArchimedeanGL₃ K m) :
    prodTranslatesOutsidePlaces C D i μ j z (Function.update Φ v Φv) Ψ (Function.update x.1 v y, x.2) S T g =
      IteratedGodementSection C Φv (i v) (μ v) m (g.1 v * y) * prodTranslatesOutsidePlaces C D i μ j z Φ Ψ x (insert v S) T g := by
  have hc : Sᶜ = insert v (insert v S)ᶜ := by
    ext w; by_cases h : w = v <;> simp [h, hv]
  have hn : v ∉ (insert v S)ᶜ := by simp
  unfold prodTranslatesOutsidePlaces
  rw [hc, Finset.prod_insert hn, ← mul_assoc]
  simp only [Function.update_self]
  congr 2
  refine Finset.prod_congr rfl fun w hw => ?_
  have hwv : w ≠ v := fun h => hn (h ▸ hw)
  simp only [Function.update_of_ne hwv]

theorem tau_splitC (Φ : RP K → Tw ℝ) (Ψ : CP K → Tw ℂ) (x : ArchimedeanGL₃ K m) (S : Finset (RP K)) {T : Finset (CP K)}
    {v : CP K} (hv : v ∉ T) (Ψv : Tw ℂ) (y : G ℂ m) (g : ArchimedeanGL₃ K m) :
    prodTranslatesOutsidePlaces C D i μ j z Φ (Function.update Ψ v Ψv) (x.1, Function.update x.2 v y) S T g =
      IteratedGodementSection D Ψv (j v) (z v) m (g.2 v * y) * prodTranslatesOutsidePlaces C D i μ j z Φ Ψ x S (insert v T) g := by
  have hc : Tᶜ = insert v (insert v T)ᶜ := by
    ext w; by_cases h : w = v <;> simp [h, hv]
  have hn : v ∉ (insert v T)ᶜ := by simp
  unfold prodTranslatesOutsidePlaces
  rw [hc, Finset.prod_insert hn, mul_left_comm]
  simp only [Function.update_self]
  congr 2
  refine Finset.prod_congr rfl fun w hw => ?_
  have hwv : w ≠ v := fun h => hn (h ▸ hw)
  simp only [Function.update_of_ne hwv]

def Cl (m : ℕ) (S : Finset (RP K)) (T : Finset (CP K)) : Prop := ∀ φ : ArchimedeanGL₃ K m → ℂ, Continuous φ →
  (∀ w ∈ S, ∀ g : ArchimedeanGL₃ K m, IsLowerBorelSection (fun a : Fin m => C.ch (i w a) (μ w a)) fun y => φ (Function.update g.1 w y, g.2)) →
  (∀ w ∈ T, ∀ g : ArchimedeanGL₃ K m, IsLowerBorelSection (fun a : Fin m => D.ch (j w a) (z w a)) fun y => φ (g.1, Function.update g.2 w y)) →
  (∀ g g' : ArchimedeanGL₃ K m, (∀ w ∈ S, g.1 w = g'.1 w) → (∀ w ∈ T, g.2 w = g'.2 w) → φ g = φ g') →
  ∀ (Φ : RP K → Tw ℝ) (Ψ : CP K → Tw ℂ) (x : ArchimedeanGL₃ K m) (h : C(ArchimedeanMaximalCompact K m, ℂ)),
    (∀ κ, h κ = φ (kI κ) * prodTranslatesOutsidePlaces C D i μ j z Φ Ψ x S T (kI κ)) → h ∈ UniformLimitSubmodule (Submodule.span ℂ (PT m C D i μ j z))

theorem cl_base : Cl C D i μ j z m ∅ ∅ := by
  intro φ hφ _ _ h3 Φ Ψ x h hh ε hε
  refine ⟨φ 1 • _, Submodule.smul_mem _ _ (Submodule.subset_span ⟨Φ, Ψ, x, rfl⟩), fun κ => ?_⟩
  rw [hh, h3 (kI κ) 1 (by simp) (by simp)]
  simpa [prodTranslatesOutsidePlaces] using hε.le

theorem partialPlacesClosure_insert_real (hA : ApI) (hJ : GodementEqJacquetIntegral) (hμ : ∀ w, Sh (μ w) m) (hz : ∀ w, Sh (z w) m) {v : RP K} {S : Finset (RP K)}
    {T : Finset (CP K)} (hv : v ∉ S) (ih : Cl C D i μ j z m S T) : Cl C D i μ j z m (insert v S) T := by
  intro φ hφ h1 h2 h3 Φ Ψ x h hh
  let τ : C(ArchimedeanMaximalCompact K m, ℂ) := ⟨fun κ => prodTranslatesOutsidePlaces C D i μ j z Φ Ψ x (insert v S) T (kI κ),
    (tau_cont C D i μ j z hJ hμ hz Φ Ψ x _ T).comp continuous_archimedeanMaximalCompact_inclusion⟩
  refine core hA hJ C (i v) (μ v) m (hμ v) (UniformLimitSubmodule _) (Lc_closed _) (fun κ => κ.1 v)
    ((continuous_apply v).comp continuous_fst) (fun κ y => φ (Function.update (kI κ).1 v y, (kI κ).2)) ?_
    (fun κ => h1 v (Finset.mem_insert_self _ _) (kI κ)) τ ?_ h ?_
  · refine hφ.comp (Continuous.prodMk (Continuous.update (continuous_fst.comp (continuous_archimedeanMaximalCompact_inclusion.comp continuous_fst)) v
      continuous_snd) (continuous_snd.comp (continuous_archimedeanMaximalCompact_inclusion.comp continuous_fst)))
  · intro Φv k₀ h' hh'
    refine ih (fun g => φ (Function.update g.1 v k₀.1, g.2)) ?_ ?_ ?_ ?_ (Function.update Φ v Φv) Ψ
      (Function.update x.1 v k₀.1⁻¹, x.2) h' ?_
    · exact hφ.comp (Continuous.prodMk (Continuous.update continuous_fst v continuous_const) continuous_snd)
    · intro w hw g
      have hwv : w ≠ v := fun h => hv (h ▸ hw)
      have := h1 w (Finset.mem_insert_of_mem hw) (Function.update g.1 v k₀.1, g.2)
      have e : (fun y => φ (Function.update (Function.update g.1 w y) v k₀.1, g.2)) =
          fun y => φ (Function.update (Function.update g.1 v k₀.1) w y, g.2) :=
        funext fun y => by rw [Function.update_comm hwv]
      show IsLowerBorelSection _ (fun y => φ (Function.update (Function.update g.1 w y) v k₀.1, g.2))
      rw [e]; exact this
    · intro w hw g
      exact h2 w hw (Function.update g.1 v k₀.1, g.2)
    · intro g g' a b
      refine h3 _ _ (fun w hw => ?_) b
      by_cases hwv : w = v
      · subst hwv; simp
      · simpa [Function.update_of_ne hwv] using a w (by simpa [hwv] using hw)
    · intro κ
      rw [hh', tau_splitR C D i μ j z Φ Ψ x T hv Φv k₀.1⁻¹ (kI κ), mul_assoc]
      rfl
  · intro κ
    rw [hh κ]
    have : Function.update (kI κ).1 v (κ.1 v).1 = (kI κ).1 := Function.update_eq_self v (kI κ).1
    simp only [this]
    rfl

theorem partialPlacesClosure_insert_complex (hA : ApI) (hJ : GodementEqJacquetIntegral) (hμ : ∀ w, Sh (μ w) m) (hz : ∀ w, Sh (z w) m) {v : CP K} {S : Finset (RP K)}
    {T : Finset (CP K)} (hv : v ∉ T) (ih : Cl C D i μ j z m S T) : Cl C D i μ j z m S (insert v T) := by
  intro φ hφ h1 h2 h3 Φ Ψ x h hh
  let τ : C(ArchimedeanMaximalCompact K m, ℂ) := ⟨fun κ => prodTranslatesOutsidePlaces C D i μ j z Φ Ψ x S (insert v T) (kI κ),
    (tau_cont C D i μ j z hJ hμ hz Φ Ψ x S _).comp continuous_archimedeanMaximalCompact_inclusion⟩
  refine core hA hJ D (j v) (z v) m (hz v) (UniformLimitSubmodule _) (Lc_closed _) (fun κ => κ.2 v)
    ((continuous_apply v).comp continuous_snd) (fun κ y => φ ((kI κ).1, Function.update (kI κ).2 v y)) ?_
    (fun κ => h2 v (Finset.mem_insert_self _ _) (kI κ)) τ ?_ h ?_
  · refine hφ.comp (Continuous.prodMk (continuous_fst.comp (continuous_archimedeanMaximalCompact_inclusion.comp continuous_fst))
      (Continuous.update (continuous_snd.comp (continuous_archimedeanMaximalCompact_inclusion.comp continuous_fst)) v continuous_snd))
  · intro Ψv k₀ h' hh'
    refine ih (fun g => φ (g.1, Function.update g.2 v k₀.1)) ?_ ?_ ?_ ?_ Φ (Function.update Ψ v Ψv)
      (x.1, Function.update x.2 v k₀.1⁻¹) h' ?_
    · exact hφ.comp (Continuous.prodMk continuous_fst (Continuous.update continuous_snd v continuous_const))
    · intro w hw g
      exact h1 w hw (g.1, Function.update g.2 v k₀.1)
    · intro w hw g
      have hwv : w ≠ v := fun h => hv (h ▸ hw)
      have := h2 w (Finset.mem_insert_of_mem hw) (g.1, Function.update g.2 v k₀.1)
      have e : (fun y => φ (g.1, Function.update (Function.update g.2 w y) v k₀.1)) =
          fun y => φ (g.1, Function.update (Function.update g.2 v k₀.1) w y) :=
        funext fun y => by rw [Function.update_comm hwv]
      show IsLowerBorelSection _ (fun y => φ (g.1, Function.update (Function.update g.2 w y) v k₀.1))
      rw [e]; exact this
    · intro g g' a b
      refine h3 _ _ a (fun w hw => ?_)
      by_cases hwv : w = v
      · subst hwv; simp
      · simpa [Function.update_of_ne hwv] using b w (by simpa [hwv] using hw)
    · intro κ
      rw [hh', tau_splitC C D i μ j z Φ Ψ x S hv Ψv k₀.1⁻¹ (kI κ), mul_assoc]
      rfl
  · intro κ
    rw [hh κ]
    have : Function.update (kI κ).2 v (κ.2 v).1 = (kI κ).2 := Function.update_eq_self v (kI κ).2
    simp only [this]
    rfl
end

theorem godementTranslateDensityOfJacquet_holds : GodementTranslateDensityOfJacquet := by
  intro hA hJ K _ _ m C D i μ j z F hμ hz hF h1 h2 ε hε
  have hT : ∀ T : Finset (CP K), Cl C D i μ j z m ∅ T := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact cl_base C D i μ j z
    | insert v T hv ih => exact partialPlacesClosure_insert_complex C D i μ j z hA hJ hμ hz hv ih
  have hS : ∀ S : Finset (RP K), Cl C D i μ j z m S Finset.univ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact hT _
    | insert v S hv ih => exact partialPlacesClosure_insert_real C D i μ j z hA hJ hμ hz hv ih
  let h : C(ArchimedeanMaximalCompact K m, ℂ) := ⟨fun κ => F (kI κ), hF.comp continuous_archimedeanMaximalCompact_inclusion⟩
  have := hS Finset.univ F hF (fun w _ g => h1 g w) (fun w _ g => h2 g w)
    (fun g g' a b => congrArg F (Prod.ext (funext fun w => a w (Finset.mem_univ _))
      (funext fun w => b w (Finset.mem_univ _)))) (fun _ _ => 0) (fun _ _ => 0) 1 h
    (fun κ => by simp [prodTranslatesOutsidePlaces, h])
  exact this ε hε
end ArchimedeanWhittakerTheory.GodementSectionDensity
end
end
