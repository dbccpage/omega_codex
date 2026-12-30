import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathHypotheses
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.Kernels
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.SmallLevels
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.LocalSections
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.IdempotentCut
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.GammaBounds
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.SphericalSums
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.QuotientIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.IwasawaDecomposition
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
section fam
open UnitaryLift SymplecticTransfer Complex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
open Classical in
def fam (σ0 : Sigma0 ψ n κ) (F : ∀ v : V E, LocalOddUnitary n v → ℂ) (N : ℕ) (f : LocalSectionFamilies₂ σ0.S n) (sg : ℤ) (ς : ℝ) :
    ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ := fun τ v g =>
  if h : ∀ w ∈ v.1, w ∉ σ0.S then sectionWhittakerIntegral (ψ.at v) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) (f ⟨v, h⟩ (sg * ς + τ * I))) g else F v g
end fam
section sp
open UnitaryLift SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
open Classical in
def PlacesBelowFinset (σ0 : Sigma0 ψ n κ) : Finset (V E) := σ0.S1.image orb
def IsLocalWhittakerTestFunction (ψ : UnramifiedTraceCharacter E) {v : V E} (f : LocalOddUnitary n v → ℂ) : Prop := FSmooth f ∧
  (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, f (x * g) = semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument x) * f g) ∧
  (∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ C) ∧
  ∃ m0 : LocalOddUnitary n v → ℂ, IsLocallyConstant m0 ∧ HasCompactSupport m0 ∧
    (∀ g, ∫ x, m0 x * f (g * x) ∂haarAny (LocalOddUnitary n v) = f g) ∧ ∀ j, 1 ≤ j → j ≤ n →
      ∀ ν : MeasureTheory.Measure (UnitaryLift.UQ n j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m0 (x * u.1 * y) ∂ν = 0
def wS (σ0 : Sigma0 ψ n κ) (t : UnitaryWhittaker.ArchimedeanTestVectors σ0) (F : ∀ v : V E, LocalOddUnitary n v → ℂ) (g : UnitaryLift.AdelicOddUnitary E n) : ℂ :=
  t.w g * ∏ v ∈ PlacesBelowFinset σ0, F v (pV v g)
def cut (σ0 : Sigma0 ψ n κ) (x : UnitaryLift.AdelicOddUnitary E n) : UnitaryLift.AdelicOddUnitary E n := Classical.epsilon fun y : UnitaryLift.AdelicOddUnitary E n =>
  (∀ w, archimedeanProjection w y = archimedeanProjection w x) ∧ (∀ v ∈ PlacesBelowFinset σ0, pV v y = pV v x) ∧ ∀ v ∉ PlacesBelowFinset σ0, pV v y = 1
end sp
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open SymplecticTransfer
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem rightTranslate_mul₄ {X : Type} (a b : G) (f : G → X) : rt (a * b) f = rt a (rt b f) := by
  funext g; simp [rt, mul_assoc]
theorem rightTranslate_one₁₀ {X : Type} (f : G → X) : rt (1 : G) f = f := by funext g; simp [rt]
theorem continuous_of_fSmooth {X : Type} [TopologicalSpace X] {f : G → X} (h : FSmooth f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hU : {h | rt h f = f} ∈ 𝓝 (1 : G) := h.mem_nhds (by simp [rightTranslate_one₁₀])
  have h2 : (fun x => g⁻¹ * x) ⁻¹' {h | rt h f = f} ∈ 𝓝 g :=
    (continuous_mul_left g⁻¹).continuousAt.preimage_mem_nhds (by simpa using hU)
  have : ∀ᶠ x in 𝓝 g, f x = f g := by
    filter_upwards [h2] with x hx
    have := congrFun hx g
    simpa [rt] using this
  exact tendsto_nhds_of_eventually_eq this
variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
theorem haarN_univ_isHaarMeasure_and_mass_one (J : Subgroup G) (hJ : IsCompact (J : Set G)) :
    (normalizedHaar J Set.univ).IsHaarMeasure ∧ normalizedHaar J Set.univ Set.univ = 1 := by
  haveI : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let K0 : TopologicalSpace.PositiveCompacts J := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact Classical.epsilon_spec (p := fun μ : Measure J => μ.IsHaarMeasure ∧ μ Set.univ = 1)
    ⟨Measure.haarMeasure K0, inferInstance, Measure.haarMeasure_self⟩
theorem compact_average_eq_sum_translates (J : Subgroup G) (hJ : IsCompact (J : Set G)) {W : G → ℂ} (hW : FSmooth W) :
    ∃ (T : Finset (G → ℂ)) (c : (G → ℂ) → ℝ), (∀ F ∈ T, ∃ j ∈ J, F = rt j W) ∧
      (fun g => ∫ j : J, W (g * j.1) ∂normalizedHaar J Set.univ) = ∑ F ∈ T, (c F : ℂ) • F := by
  classical
  haveI : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  obtain ⟨hH, h1⟩ := haarN_univ_isHaarMeasure_and_mass_one J hJ
  set μ := normalizedHaar J Set.univ
  haveI : IsFiniteMeasure μ := ⟨by rw [h1]; exact ENNReal.one_lt_top⟩
  let Φ : J → G → ℂ := fun j => rt j.1 W
  have hΦ : IsLocallyConstant Φ := by
    refine (IsLocallyConstant.iff_eventually_eq Φ).2 fun x => ?_
    have hU : {h | rt h W = W} ∈ 𝓝 (1 : G) := hW.mem_nhds (by simp [rightTranslate_one₁₀])
    have h2 : (fun y : J => x.1⁻¹ * y.1) ⁻¹' {h | rt h W = W} ∈ 𝓝 x :=
      ((continuous_mul_left x.1⁻¹).comp continuous_subtype_val).continuousAt.preimage_mem_nhds
        (by simpa using hU)
    filter_upwards [h2] with y hy
    show rt y.1 W = rt x.1 W
    have e : y.1 = x.1 * (x.1⁻¹ * y.1) := by group
    rw [e, rightTranslate_mul₄, hy]
  have hfin := hΦ.range_finite
  refine ⟨hfin.toFinset, fun F => (μ.real {j | Φ j = F}), fun F hF => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hfin.mem_toFinset.1 hF
    exact ⟨j.1, j.2, rfl⟩
  funext g
  have hm : ∀ F, MeasurableSet {j | Φ j = F} := fun F => (hΦ.isClopen_fiber F).isOpen.measurableSet
  have e : ∀ j : J, W (g * j.1) = ∑ F ∈ hfin.toFinset, ({j | Φ j = F} : Set J).indicator (fun _ => F g) j := by
    intro j
    rw [Finset.sum_eq_single (Φ j)]
    · simp [Set.indicator, Φ, rt]
    · intro F _ hF
      simp only [Set.indicator, Set.mem_setOf_eq]
      rw [if_neg (Ne.symm hF)]
    · intro h; exact absurd (hfin.mem_toFinset.2 ⟨j, rfl⟩) h
  simp only [e]
  rw [integral_finset_sum _ fun F _ => (integrable_const _).indicator (hm F)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [integral_indicator_const _ (hm F), Complex.real_smul]
theorem compact_average_mem_of_rInv (J : Subgroup G) (hJ : IsCompact (J : Set G)) {𝒲 : Submodule ℂ (G → ℂ)} (h𝒲 : IsRightInvariantSpace 𝒲)
    (hs : ∀ f ∈ 𝒲, FSmooth f) {W : G → ℂ} (hW : W ∈ 𝒲) :
    (fun g => ∫ j : J, W (g * j.1) ∂normalizedHaar J Set.univ) ∈ 𝒲 := by
  obtain ⟨T, c, hT, e⟩ := compact_average_eq_sum_translates J hJ (hs W hW)
  rw [e]
  refine Submodule.sum_mem _ fun F hF => Submodule.smul_mem _ _ ?_
  obtain ⟨j, -, rfl⟩ := hT F hF
  exact h𝒲 j W hW
end gen
theorem tprod_zero {ι : Type} {f : ι → ℂ} (hf : Multipliable f) {i : ι} (hi : f i = 0) : ∏' j, f j = 0 := by
  have h1 := hf.hasProd
  have h2 : Tendsto (fun s : Finset ι => ∏ j ∈ s, f j) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {i}] with s hs
    exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self i)) hi).symm
  exact tendsto_nhds_unique h1 h2
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem spec_eq (hB : UnitaryWhittaker.Base) (hU : Unr E) (hPl : UnitaryWhittaker.PlaceDecomposition ψ n) (hSm : UnitaryWhittaker.SmoothedVectorProperties ψ m) {A B : UnitaryLift.AdelicOddUnitary E n → ℂ}
    (hA : A ∈ C2 (ΓG E n) (𝒩G E n) m.μ m.D) (hB' : B ∈ C2 (ΓG E n) (𝒩G E n) m.μ m.D)
    (key : ∀ σ, IsCusp m σ → ∀ φ, UnitaryWhittaker.SmV m σ φ → ∫ g in m.D, A g * φ g ∂m.μ = ∫ g in m.D, B g * φ g ∂m.μ) :
    A = B := by
  have hΓ : ΓG E n = UnitaryWhittaker.ΓU _ := hPl.2.2.2.2.2.2.2.2.2.2.1
  have h𝒩 : 𝒩G E n = (UnitaryWhittaker.unitaryDatumG E n).𝒩 := hPl.2.2.2.2.2.2.2.2.2.2.2.1
  have spec := ((hB.2.2.2.2.2 E _ _ (UnitaryWhittaker.unitaryDatumG E n) hU) m.μ m.haar).2.2.2 m.D (hΓ ▸ m.fd)
  rw [← hΓ, ← h𝒩] at spec
  have CC := SymplecticTransfer.AbstractUnfolding.C2_sub hA hB'
  refine sub_eq_zero.1 (spec.2 _ CC fun σ hσ f hf => ?_)
  have hσ' := SymplecticTransfer.AbstractUnfolding.cuspRep_cj hσ
  have hf' : star f ∈ SymplecticTransfer.AbstractUnfolding.cj σ := by simpa [SymplecticTransfer.AbstractUnfolding.mem_conjSubmodule₃] using hf
  have Cf := hσ'.1.1 hf'
  have e : (fun g => (A - B) g * starRingEnd ℂ (f g)) = fun g => (A - B) g * (star f) g := rfl
  rw [e]
  refine SymplecticTransfer.AbstractUnfolding.pair_dense CC.2.2.1 Cf.2.2.1 fun ε hε => ?_
  obtain ⟨φ', h1, h2, -⟩ := (hSm _ hσ').2.2.1 _ hf' ∅ isCompact_empty ε hε
  have C' := hσ'.1.1 h1.1
  refine ⟨φ', C'.2.2.1, h2, ?_⟩
  simp only [Pi.sub_apply, sub_mul]
  have i1 : Integrable (fun g => A g * φ' g) (m.μ.restrict m.D) := hA.2.2.1.integrable_mul C'.2.2.1
  have i2 : Integrable (fun g => B g * φ' g) (m.μ.restrict m.D) := hB'.2.2.1.integrable_mul C'.2.2.1
  rw [integral_sub i1 i2]
  exact sub_eq_zero.2 (key _ hσ' φ' h1)
theorem key36 {κ' : ℝ} (hPl : UnitaryWhittaker.PlaceDecomposition ψ n) (hFl : UnitaryWhittaker.UnitaryFlathTheorem ψ m) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ0 κ') (t : UnitaryWhittaker.ArchimedeanTestVectors σ0)
    {β : ArchimedeanUnitarySubgroup E n → NNReal} (hβ : UnitaryWhittaker.IsArchimedeanBruhatFunction β) {c : ℝ} {A B : UnitaryLift.AdelicOddUnitary E n → ℂ}
    (hA : A ∈ C2 (ΓG E n) (𝒩G E n) m.μ m.D) (hB : B ∈ C2 (ΓG E n) (𝒩G E n) m.μ m.D)
    {fA fB : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ} {hA' hB' : ℝ → ℂ}
    (UA : ∀ σ φ, IsCusp m σ → UnitaryWhittaker.SmV m σ φ → (Wφ ψ m φ = 0 → ∫ g in m.D, A g * φ g ∂m.μ = 0) ∧
      ∀ (WR : UnitaryLift.AdelicOddUnitary E n → ℂ) (W : ∀ v : V E, LocalOddUnitary n v → ℂ),
        (∀ v, FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C) → (∀ᶠ v in cofinite, UnitaryLift.IsNormalizedSphericalOddUnitary (W v)) →
        (∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Wφ ψ m φ (g * x) = WR g * ∏ᶠ v, W v (pV v x)) → Wφ ψ m φ ≠ 0 →
        (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (fA τ v)) ∧ (Integrable fun τ => hA' τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (fA τ v)) ∧
        ∫ g in m.D, A g * φ g ∂m.μ =
          c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (WR y.1 * t.w y.1) ∂haarAny _) * ∫ τ, hA' τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (fA τ v))
    (UB : ∀ σ φ, IsCusp m σ → UnitaryWhittaker.SmV m σ φ → (Wφ ψ m φ = 0 → ∫ g in m.D, B g * φ g ∂m.μ = 0) ∧
      ∀ (WR : UnitaryLift.AdelicOddUnitary E n → ℂ) (W : ∀ v : V E, LocalOddUnitary n v → ℂ),
        (∀ v, FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C) → (∀ᶠ v in cofinite, UnitaryLift.IsNormalizedSphericalOddUnitary (W v)) →
        (∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Wφ ψ m φ (g * x) = WR g * ∏ᶠ v, W v (pV v x)) → Wφ ψ m φ ≠ 0 →
        (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (fB τ v)) ∧ (Integrable fun τ => hB' τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (fB τ v)) ∧
        ∫ g in m.D, B g * φ g ∂m.μ =
          c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (WR y.1 * t.w y.1) ∂haarAny _) * ∫ τ, hB' τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (fB τ v))
    (hzero : ∀ 𝒲 : WMs E n, (∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v)) → ∀ w ∈ σ0.S1,
      (∀ y, ¬ IsIsomorphicViaPlace (atO w) (𝒲 (orb w)) ((σ0.τ0 w).tw y)) → ∀ W ∈ 𝒲 (orb w), ∀ τ,
        OddUnitaryWhittakerIntegral W (fA τ (orb w)) = 0 ∧ OddUnitaryWhittakerIntegral W (fB τ (orb w)) = 0)
    (hloc : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ W : ∀ v : V E, LocalOddUnitary n v → ℂ, IsPureTensorOddUnitary 𝒲 W → (∀ v, ∃ C, ∀ g, ‖W v g‖ ≤ C) →
      (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (fA τ v)) → (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (fB τ v)) →
      ∫ τ, hA' τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (fA τ v) = ∫ τ, hB' τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (fB τ v)) :
    ∀ σ, IsCusp m σ → ∀ φ, UnitaryWhittaker.SmV m σ φ → ∫ g in m.D, A g * φ g ∂m.μ = ∫ g in m.D, B g * φ g ∂m.μ := by
  intro σ hσ φ hφ
  by_cases hgen : Generic ψ m σ
  swap
  · have h0 : Wφ ψ m φ = 0 := by
      funext g
      by_contra hne
      exact hgen ⟨rt g φ, hσ.1.2.1 g φ hφ.1, by simpa only [UnitaryLift.Wφ, rt, mul_one, Pi.zero_apply] using hne⟩
    rw [(UA σ φ hσ hφ).1 h0, (UB σ φ hσ hφ).1 h0]
  obtain ⟨⟨𝒲, hC⟩, hF⟩ := hFl σ hσ hgen
  obtain ⟨-, hdec, hbd, -⟩ := hF 𝒲 hC
  obtain ⟨K, f, rfl, hf⟩ := hdec φ hφ
  have intA : ∀ j, Integrable (fun g => A g * f j g) (m.μ.restrict m.D) := fun j =>
    hA.2.2.1.integrable_mul (hσ.1.1 (hf j).1.1).2.2.1
  have intB : ∀ j, Integrable (fun g => B g * f j g) (m.μ.restrict m.D) := fun j =>
    hB.2.2.1.integrable_mul (hσ.1.1 (hf j).1.1).2.2.1
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [integral_finset_sum _ fun j _ => intA j, integral_finset_sum _ fun j _ => intB j]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hfj, WR, W, hOcc, hpure, hfac⟩ := hf j
  by_cases h0 : Wφ ψ m (f j) = 0
  · rw [(UA σ _ hσ hfj).1 h0, (UB σ _ hσ hfj).1 h0]
  have hWok : ∀ v, FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C := fun v =>
    ⟨(hC.1 v).1.2.2.1 _ (hpure.1 v), (hC.1 v).2.1 _ (hpure.1 v), (hbd W hpure).1 v⟩
  obtain ⟨mA, -, eA⟩ := (UA σ _ hσ hfj).2 WR W hWok hpure.2 hfac h0
  obtain ⟨mB, -, eB⟩ := (UB σ _ hσ hfj).2 WR W hWok hpure.2 hfac h0
  rw [eA, eB]
  by_cases hI : ∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (WR y.1 * t.w y.1) ∂haarAny _ = 0
  · simp [hI]
  congr 1
  obtain ⟨g0, hg0⟩ : ∃ g, Wφ ψ m (f j) g ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (funext h)
  obtain ⟨e, he⟩ := hPl.2.2.2.2.1
  obtain ⟨⟨y0, x0⟩, hyx⟩ := e.surjective g0
  rw [← hyx, he, hfac _ y0.2 _ x0.2] at hg0
  have hP0 : ∏ᶠ v, W v (pV v x0.1) ≠ 0 := right_ne_zero_of_mul hg0
  have hCont : ∀ x, Contains m σ (σ0.re x) (archimedeanInclusion₂ x) := by
    refine (h34.2 t).2.2.2.2 σ (f j) β hσ hfj hβ x0.1 x0.2 ?_
    have e2 : (fun y : ArchimedeanUnitarySubgroup E n => ((β y : ℝ) : ℂ) * (Wφ ψ m (f j) (y.1 * x0.1) * t.w y.1)) =
        fun y => (∏ᶠ v, W v (pV v x0.1)) * (((β y : ℝ) : ℂ) * (WR y.1 * t.w y.1)) := by
      funext y; rw [hfac _ y.2 _ x0.2]; ring
    rw [e2, integral_const_mul]
    exact mul_ne_zero hP0 hI
  by_cases hiso : ∀ w ∈ σ0.S1, ∃ y, IsIsomorphicViaPlace (atO w) (𝒲 (orb w)) ((σ0.τ0 w).tw y)
  · choose! zz hzz using hiso
    have hT : InT m σ0 σ 𝒲 zz := ⟨hσ, hgen, hC, hCont, fun w hw => hzz w hw⟩
    exact hloc σ 𝒲 zz hT W hpure (fun v => (hbd W hpure).1 v) mA mB
  · push_neg at hiso
    obtain ⟨w, hw, hno⟩ := hiso
    have z1 : ∀ τ, ∏' v, OddUnitaryWhittakerIntegral (W v) (fA τ v) = 0 := fun τ =>
      tprod_zero (mA τ) (hzero 𝒲 hC.1 w hw hno _ (hpure.1 _) τ).1
    have z2 : ∀ τ, ∏' v, OddUnitaryWhittakerIntegral (W v) (fB τ v) = 0 := fun τ =>
      tprod_zero (mB τ) (hzero 𝒲 hC.1 w hw hno _ (hpure.1 _) τ).2
    simp [z1, z2]
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem whittaker_localSpace_at_place {S : Finset (Pl E)} (φ : UnitaryLift.Datum S n b0) (ψ : UnramifiedTraceCharacter E) (du : Bool) (v : RealSubfieldPlacesOutside S) (hOK : IsUnramifiedAdditiveDatum (ψ.at v.1)) :
    ∀ W ∈ φ.DatumWhittakerModel ψ du v, UnitaryLift.WhL (ψ.at v.1) W := by
  have hp := UnitaryConverseTheorem.KernelWhittakerFamily.isWhittaker_of_mem_localProduct (χ := ψ.at v.1) (P := fun w => ((φ.F v) w).FamilyWhittakerModel (ψ.at v.1 w) (UnitaryLift.zc (φ.Z v) w))
    fun w W h => SymplecticTransfer.Fam.isWhittakerFunctionGL_of_mem_WM h
  intro W hW
  cases du
  · simp only [UnitaryLift.Datum.DatumWhittakerModel, UnitaryLift.WhittakerModelOverPlaces, Bool.false_eq_true, if_false] at hW
    exact hp W hW
  · simp only [UnitaryLift.Datum.DatumWhittakerModel, UnitaryLift.WhittakerModelOverPlaces, if_true] at hW
    obtain ⟨W', h, rfl⟩ := UnitaryLift.mem_dualFunctionSpace_iff.1 hW
    exact UnitaryConverseTheorem.KernelWhittakerFamily.isWhittaker_dual hOK (hp _ h)
theorem subgroupAverage_eq_self_of_invariant {v : V E} {J : Subgroup (LocalOddUnitary n v)} (hJ : IsCompact (J : Set (LocalOddUnitary n v))) {W : LocalOddUnitary n v → ℂ}
    (hW : ∀ j ∈ J, SymplecticTransfer.rt j W = W) : subgroupAverage J W = W := by
  obtain ⟨hH, h1⟩ := haarN_univ_isHaarMeasure_and_mass_one J hJ
  funext g
  have e : ∀ j : J, W (g * j.1) = W g := fun j => congrFun (hW j.1 j.2) g
  simp only [subgroupAverage, e, integral_const, smul_eq_mul, Measure.real, h1]
  simp
theorem subgroupAverage_mem_of_irrAdmFn {v : V E} {N : ℕ} (hN : N ≠ 0) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (h𝒲 : IrrAdmFn 𝒲) {W : LocalOddUnitary n v → ℂ}
    (hW : W ∈ 𝒲) : subgroupAverage (PrincipalCongruenceOddUnitary n v N) W ∈ 𝒲 :=
  compact_average_mem_of_rInv _ (isCompact_KN_of_ne_zero hN) h𝒲.1 h𝒲.2.2.1 hW
theorem local_zeta_extension_eq_mul_zeta_average (hExt : ExtensionByZeroAll) (hn : 1 ≤ n) (v : V E) (hOK : IsUnramifiedAdditiveDatum (ψ.at v)) {N : ℕ} (hN : N ≠ 0) (hb0 : 0 ≤ b0) {ς : ℝ}
    (hς : b0 + n + 1 < ς) :
    ∃ c : ℝ, 0 < c ∧ (PrincipalCongruenceOddUnitary n v N = OddUnitaryIntegralPoints n v → c = 1) ∧ ∀ (P : Submodule ℂ (FnL n v)) (sg : ℤ) (f : ℂ → LocalEvenUnitary n v → FnL n v),
      (sg = 1 ∨ sg = -1) → (∀ W ∈ P, WhL (ψ.at v) W) → HolSec P b0 sg f →
      (∀ s : ℂ, b0 + 1 < sg * s.re → ∀ h, UnitaryLift.emb h ∈ PrincipalCongruenceOddUnitary n v N → SymplecticTransfer.rt h (f s) = f s) →
      ∀ W : LocalOddUnitary n v → ℂ, FSmooth W → IsUnitaryWhittakerFunction (ψ.at v) W → (∃ C, ∀ g, ‖W g‖ ≤ C) → ∀ s : ℂ, sg * s.re = ς →
        OddUnitaryWhittakerIntegral W (sectionWhittakerIntegral (ψ.at v) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) (f s))) = c * EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v N) W) (f s) := by
  obtain ⟨c, c0, c1, hsec, hbd⟩ := hExt E n v (ψ.at v) hn hOK (PrincipalCongruenceOddUnitary n v N) (isOpen_oddUnitaryCongruenceSubgroup hN) (oddUnitaryCongruenceSubgroup_le N)
  refine ⟨c, c0, c1, fun P sg f hsg hWh hf hlev W hW1 hW2 hW3 s hs => ?_⟩
  obtain ⟨B, -, hB⟩ := hbd P b0 sg f ς hsg hb0 hς hWh hf hlev
  have hs' : b0 + 1 < sg * s.re := by rw [hs]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact (hsec P _ (f s) (hf.1 s hs') hWh (hlev s hs')).2.2.2.2.2.2 W hW1 hW2 ((hB s hs).2 W hW1 hW2 hW3)
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem mem_orb' (w : Pl E) : w ∈ (orb w).1 := by simp [orb]
theorem conjPlace_mem_orbit (w : Pl E) : cP w ∈ (orb w).1 := by simp [orb]
theorem mem_SP_iff_not_forall_notMem {v : V E} : v ∈ PlacesBelowFinset σ0 ↔ ¬ ∀ w ∈ v.1, w ∉ σ0.S := by
  classical
  simp only [PlacesBelowFinset, Finset.mem_image, not_forall, not_not]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, mem_orb' w, Finset.mem_union_left _ hw⟩
  · rintro ⟨w, hwv, hwS⟩
    rcases Finset.mem_union.1 hwS with h | h
    · exact ⟨w, h, UnitaryWhittaker.Pl.orb_eq hwv⟩
    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h
      exact ⟨w', hw', UnitaryWhittaker.Pl.orb_eq' (conjPlace_mem_orbit w') hwv⟩
theorem orb_inj {w w' : Pl E} (hw : w ∈ σ0.S1) (hw' : w' ∈ σ0.S1) (h : orb w = orb w') : w = w' := by
  have h1 : w' ∈ (orb w).1 := h ▸ mem_orb' w'
  simp only [orb, Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with e | e
  · exact e.symm
  · exact absurd (e ▸ hw') (σ0.sp w hw)
open Classical in
def ext1 {S : Finset (Pl E)} (F : RealSubfieldPlacesOutside S → ℂ) (v : V E) : ℂ := if h : ∀ w ∈ v.1, w ∉ S then F ⟨v, h⟩ else 1
theorem hasProd_ext1 {S : Finset (Pl E)} {F : RealSubfieldPlacesOutside S → ℂ} {a : ℂ} (h : HasProd F a) : HasProd (ext1 F) a := by
  classical
  have hinj : Function.Injective (Subtype.val : RealSubfieldPlacesOutside S → V E) := Subtype.val_injective
  refine (hinj.hasProd_iff (f := ext1 F) (a := a) fun v hv => ?_).1 ?_
  · have : ¬ ∀ w ∈ v.1, w ∉ S := fun h' => hv ⟨⟨v, h'⟩, rfl⟩
    simp [ext1, this]
  · have e : ext1 F ∘ Subtype.val = F := funext fun v => by simp only [Function.comp, ext1, dif_pos v.2]
    rwa [e]
theorem hasProd_fin {ι : Type} {f : ι → ℂ} (h : (Function.mulSupport f).Finite) : HasProd f (∏ᶠ i, f i) := by
  rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
  exact hasProd_prod_of_ne_finset_one fun b hb => by simpa using hb
theorem eventually_KN_eq_KG {S : Finset (Pl E)} {N : ℕ} (hN : N ≠ 0) : ∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, PrincipalCongruenceOddUnitary n v.1 N = OddUnitaryIntegralPoints n v.1 := by
  have h1 : {w : Pl E | ‖toV w (N : E)‖ ≠ 1}.Finite := UnitaryConverseTheorem.hasFiniteMulSupport_norm_toCompletion ((Nat.cast_ne_zero (R := E)).2 hN)
  have h2 := UnitaryConverseTheorem.KD.finite_places_below_of_finite (S := S) h1
  filter_upwards [h2.eventually_cofinite_notMem] with v hv
  refine KN_eq_oddIntegralSubgroup_of_norm_eq_one fun w => ?_
  by_contra h
  exact hv ⟨w, by simpa [toV, map_natCast] using h⟩
theorem exists_local_zeta_data (hExt : ExtensionByZeroAll) (hn : 1 ≤ n) (hOK : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v)) (hb0 : 0 ≤ b0) {ς : ℝ} (hς : b0 + n + 1 < ς)
    {φ : Datum σ0.S n b0} (pk : LocalPack m σ0 φ) {ξ : LocalFunctionFamilies σ0.S n} (d : pk.AdmissibleSectionData ℒ ξ) {N : ℕ} (hN : N ≠ 0)
    (hNA : Lvl b0 1 d.fA N) (hNB : Lvl b0 (-1) d.fB N) {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z)
    (W : ∀ v : V E, LocalOddUnitary n v → ℂ) (hW : IsPureTensorOddUnitary 𝒲 W) (hWb : ∀ v, ∃ C, ∀ g, ‖W v g‖ ≤ C) :
    ∃ (S' : Finset (RealSubfieldPlacesOutside σ0.S)) (c : RealSubfieldPlacesOutside σ0.S → ℝ) (R : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ),
      (∀ v, Differentiable ℂ (R v) ∧ LocalFactorsTheory.BddStrips (R v)) ∧ (∀ v ∉ S', c v = 1 ∧ R v = 1) ∧
      (∀ v, subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1) ∈ 𝒲 v.1 ∧ ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v)
        (d.fA v) (d.fB v) (subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) (R v)) ∧
      (∀ v (s : ℂ), s.re = ς → OddUnitaryWhittakerIntegral (W v.1) (sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (d.fA v s))) =
        c v * EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) (d.fA v s)) ∧
      (∀ v (s : ℂ), s.re = -ς → OddUnitaryWhittakerIntegral (W v.1) (sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (d.fB v s))) =
        c v * EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) (d.fB v s)) := by
  classical
  have hWM : ∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v) := hT.2.2.1.1
  have hmem : ∀ v : RealSubfieldPlacesOutside σ0.S, subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1) ∈ 𝒲 v.1 := fun v => subgroupAverage_mem_of_irrAdmFn hN (hWM v.1).1 (hW.1 v.1)
  choose c hc0 hc1 hZ using fun v : RealSubfieldPlacesOutside σ0.S => local_zeta_extension_eq_mul_zeta_average (ψ := ψ) hExt hn v.1 (hOK v.1) hN hb0 hς
  choose R0 hR0L hR0 using fun v : RealSubfieldPlacesOutside σ0.S => (d.fe σ 𝒲 z hT).1 v _ (hmem v)
  have hgood : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, PrincipalCongruenceOddUnitary n v.1 N = OddUnitaryIntegralPoints n v.1 ∧ IsNormalizedSphericalOddUnitary (W v.1) ∧
      ∀ W ∈ 𝒲 v.1, IsNormalizedSphericalOddUnitary W → ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (d.fA v) (d.fB v) W 1 := by
    have h1 := eventually_KN_eq_KG (S := σ0.S) (n := n) hN
    have h2 : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, IsNormalizedSphericalOddUnitary (W v.1) :=
      (Subtype.val_injective.tendsto_cofinite).eventually hW.2
    filter_upwards [h1, h2, (d.fe σ 𝒲 z hT).2] with v a b e using ⟨a, b, e⟩
  have hfin := Filter.eventually_cofinite.1 hgood
  refine ⟨hfin.toFinset, c, fun v => if v ∈ hfin.toFinset then R0 v else 1, fun v => ?_, fun v hv => ?_,
    fun v => ⟨hmem v, ?_⟩, fun v s hs => ?_, fun v s hs => ?_⟩
  · by_cases h : v ∈ hfin.toFinset
    · simp only [h, if_true]
      obtain ⟨a, -, b⟩ := LocalFactorsTheory.laurentEntire (residueCardAbove v.1) (R0 v) (one_lt_placeResidueCard v.1) (hR0L v)
      exact ⟨a, b⟩
    · simp only [h, if_false]
      exact ⟨differentiable_const _, fun a b => ⟨1, fun s _ _ => by simp⟩⟩
  · have hg := not_not.1 fun h => hv (hfin.mem_toFinset.2 h)
    exact ⟨hc1 v hg.1, if_neg hv⟩
  · by_cases h : v ∈ hfin.toFinset
    · simp only [h, if_true]; exact hR0 v
    · simp only [h, if_false]
      have hg := not_not.1 fun h' => h (hfin.mem_toFinset.2 h')
      have e : subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1) = W v.1 :=
        subgroupAverage_eq_self_of_invariant (isCompact_KN_of_ne_zero hN) fun j hj => hg.2.1.2 j (oddUnitaryCongruenceSubgroup_le N hj)
      rw [e]
      exact hg.2.2 _ (hW.1 v.1) hg.2.1
  · exact hZ v (φ.DatumWhittakerModel ψ false v) 1 (d.fA v) (Or.inl rfl) (whittaker_localSpace_at_place φ ψ false v (hOK v.1)) (d.hol v).1
      (fun s hs h hh => hNA.2 v s hs h hh) (W v.1) ((hWM v.1).1.2.2.1 _ (hW.1 v.1)) ((hWM v.1).2.1 _ (hW.1 v.1))
      (hWb v.1) s (by simp [hs])
  · exact hZ v (φ.DatumWhittakerModel ψ true v) (-1) (d.fB v) (Or.inr rfl) (whittaker_localSpace_at_place φ ψ true v (hOK v.1)) (d.hol v).2
      (fun s hs h hh => hNB.2 v s hs h hh) (W v.1) ((hWM v.1).1.2.2.1 _ (hW.1 v.1)) ((hWM v.1).2.1 _ (hW.1 v.1))
      (hWb v.1) s (by simp [hs])
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FunctionalEquationConstant
open AdelicSymplecticBasics (Pl)
theorem norm_inv_prod_one_sub_sub_one_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (M : Multiset ℂ) (hM : ∀ a ∈ M, ‖a‖ ≤ ε) :
    (M.map fun a => 1 - a).prod ≠ 0 ∧
      ‖((M.map fun a => 1 - a).prod)⁻¹ - 1‖ ≤ (2 ^ (Multiset.card M + 1) - 2) * ε := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    obtain ⟨i1, i2⟩ := ih fun b hb => hM b (Multiset.mem_cons_of_mem hb)
    have ha : ‖a‖ ≤ ε := hM a (Multiset.mem_cons_self a M)
    have l1 : 1 / 2 ≤ ‖1 - a‖ := by
      have := norm_sub_norm_le (1 : ℂ) a
      simp only [norm_one] at this
      linarith
    have n1 : (1 - a) ≠ 0 := fun e => by rw [e] at l1; norm_num at l1
    set U := ((M.map fun a => 1 - a).prod)⁻¹ with hU
    set b := (1 - a)⁻¹ - 1 with hb
    have bb : ‖b‖ ≤ 2 * ε := by
      have e : b = a / (1 - a) := by rw [hb]; field_simp; ring
      rw [e, norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg a]
    have b1 : ‖b‖ ≤ 1 := by linarith
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ⟨mul_ne_zero n1 i1, ?_⟩
    have e : ((1 - a) * (M.map fun a => 1 - a).prod)⁻¹ - 1 = (U - 1) + b + b * (U - 1) := by
      rw [mul_inv, ← hU, hb]; ring
    rw [e]
    have : ‖b * (U - 1)‖ ≤ ‖U - 1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) b1
    calc _ ≤ ‖U - 1‖ + ‖b‖ + ‖b * (U - 1)‖ := norm_add₃_le
      _ ≤ (2 ^ (Multiset.card M + 1) - 2) * ε + 2 * ε + (2 ^ (Multiset.card M + 1) - 2) * ε := by linarith
      _ = _ := by ring
theorem poly_inv {Q : Polynomial ℂ} {t ε : ℝ} {x : ℂ} {D : ℕ} (h0 : Q.eval 0 = 1) (hD : Q.natDegree ≤ D)
    (hr : ∀ r, Q.eval r = 0 → t ≤ ‖r‖) (ht : 0 < t) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hx : ‖x‖ ≤ ε * t) :
    Q.eval x ≠ 0 ∧ ‖(Q.eval x)⁻¹ - 1‖ ≤ 2 ^ (D + 1) * ε := by
  have hQ : Q ≠ 0 := fun e => by simp [e] at h0
  have hs := IsAlgClosed.splits Q
  have hf := hs.eq_prod_roots
  have ev : ∀ y, Q.eval y = Q.leadingCoeff * (Q.roots.map fun a => y - a).prod := fun y => by
    conv_lhs => rw [hf]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have nz : ∀ a ∈ Q.roots, a ≠ 0 := fun a ha e => by
    have := (Polynomial.mem_roots hQ).1 ha
    rw [e, Polynomial.IsRoot, h0] at this
    exact one_ne_zero this
  have fac : (Q.roots.map fun a => x - a).prod =
      (Q.roots.map fun a => 0 - a).prod * (Q.roots.map fun a => 1 - x / a).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    have := nz a ha
    field_simp
    ring
  have e1 : Q.eval x = ((Q.roots.map fun a => x / a).map fun b => 1 - b).prod := by
    rw [ev x, fac, ← mul_assoc, ← ev 0, h0, one_mul, Multiset.map_map]
    rfl
  obtain ⟨i1, i2⟩ := norm_inv_prod_one_sub_sub_one_le hε hε1 (Q.roots.map fun a => x / a) (by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    have h1 : t ≤ ‖a‖ := hr a ((Polynomial.mem_roots hQ).1 ha)
    rw [norm_div, div_le_iff₀ (ht.trans_le h1)]
    exact hx.trans (mul_le_mul_of_nonneg_left h1 hε))
  rw [← e1] at i1 i2
  refine ⟨i1, i2.trans (mul_le_mul_of_nonneg_right ?_ hε)⟩
  have : Multiset.card (Q.roots.map fun a => x / a) ≤ D := by
    rw [Multiset.card_map]
    exact (Polynomial.card_roots' Q).trans hD
  have h2 : (2 : ℝ) ^ (Multiset.card (Q.roots.map fun a => x / a) + 1) ≤ 2 ^ (D + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith
end UnitaryConverseTheorem.FunctionalEquationConstant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FunctionalEquationConstant
open UnitaryLift
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {v : V E}
def cK (n : ℕ) : ℝ := ((2 * n : ℕ) * 2 ^ ((2 * n + 1) * n + 1)) * Real.exp ((2 * n : ℕ) * 2 ^ ((2 * n + 1) * n + 1))
theorem card_Ix_le_two_mul (𝔉 : FamilyOverPlaces n v) : Fintype.card (FamilyBlockIndex 𝔉) ≤ 2 * n := by
  classical
  rw [Fintype.card_sigma]
  have h1 : ∀ w : Ov v, Fintype.card (Fin (𝔉 w).β.r) ≤ n := fun w => by
    simpa using Fintype.card_le_of_surjective _ (𝔉 w).β.surj
  have h2 : Fintype.card (Ov v) ≤ 2 := by
    rw [← Finset.card_univ, univ_placesOver_eq_pair (chosenPlaceAbove₂ v)]
    exact Finset.card_le_two
  calc _ ≤ ∑ w : Ov v, n := Finset.sum_le_sum fun w _ => h1 w
    _ = Fintype.card (Ov v) * n := by simp
    _ ≤ 2 * n := Nat.mul_le_mul_right _ h2
theorem iL_ne_zero_and_norm_inv_sub_one_le (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (z : ZZ 𝔉) (hz : ∀ j, 2 ≤ (z j).re)
    (hP : ∀ j, (lf 𝔉 ℓ j).P.eval 0 = 1 ∧ (lf 𝔉 ℓ j).P.natDegree ≤ (2 * n + 1) * n ∧
      ∀ x, (lf 𝔉 ℓ j).P.eval x = 0 → residueCardAbove v ^ (-1 / 2 : ℝ) ≤ ‖x‖) :
    UnitaryLift.iL 𝔉 ℓ z ≠ 0 ∧ ‖(UnitaryLift.iL 𝔉 ℓ z)⁻¹ - 1‖ ≤ cK n * residueCardAbove v ^ (-3 / 2 : ℝ) := by
  have q2 : 2 ≤ residueCardAbove v := SymplecticTransfer.two_le_residueCard₃ _
  have q0 : 0 < residueCardAbove v := by linarith
  set ε := residueCardAbove v ^ (-3 / 2 : ℝ) with hε
  have e0 : 0 ≤ ε := (Real.rpow_pos_of_pos q0 _).le
  have e1 : ε ≤ 1 / 2 := by
    have h1 : ε ≤ residueCardAbove v ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : (residueCardAbove v)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) q2
    linarith
  set K : ℝ := 2 ^ ((2 * n + 1) * n + 1) with hK
  have key : ∀ j, (lf 𝔉 ℓ j).P.eval ((SymplecticTransfer.qv j.1.1 : ℂ) ^ (-z j)) ≠ 0 ∧
      ‖((lf 𝔉 ℓ j).P.eval ((SymplecticTransfer.qv j.1.1 : ℂ) ^ (-z j)))⁻¹ - 1‖ ≤ K * ε := fun j => by
    obtain ⟨a, b, c⟩ := hP j
    refine poly_inv a b c (Real.rpow_pos_of_pos q0 _) e0 e1 ?_
    rw [qv_placeOver_eq_qE j.1, Complex.norm_cpow_eq_rpow_re_of_pos q0, hε, ← Real.rpow_add q0]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have := hz j
    simp only [Complex.neg_re]
    linarith
  refine ⟨Finset.prod_ne_zero_iff.2 fun j _ => (key j).1, ?_⟩
  have e : (UnitaryLift.iL 𝔉 ℓ z)⁻¹ - 1 = ∏ j, (1 + (((lf 𝔉 ℓ j).P.eval ((SymplecticTransfer.qv j.1.1 : ℂ) ^ (-z j)))⁻¹ - 1)) - 1 := by
    simp [UnitaryLift.iL, Finset.prod_inv_distrib]
  rw [e]
  refine (Finset.norm_prod_one_add_sub_one_le _ _).trans ?_
  set t := ∑ j, ‖((lf 𝔉 ℓ j).P.eval ((SymplecticTransfer.qv j.1.1 : ℂ) ^ (-z j)))⁻¹ - 1‖ with ht
  set A : ℝ := (2 * n : ℕ) * K with hA
  have K0 : 0 ≤ K := by positivity
  have A0 : 0 ≤ A := by positivity
  have t0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have t1 : t ≤ A * ε := by
    calc t ≤ ∑ j : FamilyBlockIndex 𝔉, K * ε := Finset.sum_le_sum fun j _ => (key j).2
      _ = (Fintype.card (FamilyBlockIndex 𝔉) : ℝ) * (K * ε) := by simp
      _ ≤ ((2 * n : ℕ) : ℝ) * (K * ε) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_Ix_le_two_mul 𝔉
      _ = A * ε := by rw [hA]; ring
  have t2 : t ≤ A := t1.trans (mul_le_of_le_one_right A0 (by linarith))
  have h : Real.exp t - 1 ≤ t * Real.exp t := by
    have h1 := Real.add_one_le_exp (-t)
    have e2 := Real.exp_pos t
    have m1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h1 e2.le]
  have h3 : t * Real.exp t ≤ (A * ε) * Real.exp A :=
    mul_le_mul t1 (Real.exp_le_exp.2 t2) (Real.exp_pos _).le (mul_nonneg A0 e0)
  have : cK n * ε = (A * ε) * Real.exp A := by
    rw [cK]; ring
  linarith
theorem euler_ne (hLift : Lift m σ0 ℒ) {φ : Datum σ0.S n b0} {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) {s : ℂ}
    (hs : b0 + 2 ≤ s.re) : ∏' v, (UnitaryLift.iL (φ.F v) (ℒ.at σ v.1) fun j => s + φ.Z v j)⁻¹ ≠ 0 := by
  have key : ∀ v : RealSubfieldPlacesOutside σ0.S, UnitaryLift.iL (φ.F v) (ℒ.at σ v.1) (fun j => s + φ.Z v j) ≠ 0 ∧
      ‖(UnitaryLift.iL (φ.F v) (ℒ.at σ v.1) fun j => s + φ.Z v j)⁻¹ - 1‖ ≤ cK n * residueCardAbove v.1 ^ (-3 / 2 : ℝ) := fun v => by
    refine iL_ne_zero_and_norm_inv_sub_one_le _ _ _ (fun j => ?_) fun j => ?_
    · have h2 := (abs_le.1 (φ.bd (v.pf j.1) j.2)).1
      have e : (φ.Z v j).re = (φ.z (v.pf j.1) j.2).re := rfl
      simp only [Complex.add_re]
      linarith
    · obtain ⟨a, b, c⟩ := (hLift.basic σ 𝒲 z hT j.1.1 ((φ.F v) j.1).β j.2 (((φ.F v) j.1).δ j.2)).2 _
        (Set.mem_insert _ _)
      refine ⟨a, b.trans (Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))), fun x hx => ?_⟩
      rw [← qv_placeOver_eq_qE j.1]
      exact c x hx
  exact (SymplecticTransfer.HeightCountXiIntegral.tprod_continuous_ne_zero_norm_le (UnitaryConverseAssembly.summable_residueCardAbove_rpow_neg_three_halves.mul_left (cK n))
    (l := fun v (_ : ℝ) => (UnitaryLift.iL (φ.F v) (ℒ.at σ v.1) fun j => s + φ.Z v j)⁻¹)
    (fun v => continuous_const) (fun v _ => (key v).2) (fun v _ => inv_ne_zero (key v).1)).2.1 0
end UnitaryConverseTheorem.FunctionalEquationConstant
end
end
section
open Complex MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
namespace Sh

lemma rem {F : ℂ → ℂ} (hF : Differentiable ℂ F) {s0 : ℂ} {j : ℕ} (hj : (j : ℕ∞) ≤ analyticOrderAt F s0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, s ≠ s0 → G s = F s * ((s - s0) ^ j)⁻¹ := by
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt (hF.analyticAt s0)).1 hj
  refine ⟨Function.update (fun s => F s * ((s - s0) ^ j)⁻¹) s0 (g s0), fun s => ?_,
    fun s hs => by simp [Function.update_of_ne hs]⟩
  by_cases hs : s = s0
  · subst hs
    have e : Function.update (fun z => F z * ((z - s) ^ j)⁻¹) s (g s) =ᶠ[𝓝 s] g := by
      filter_upwards [hfg] with z hz
      by_cases hz' : z = s
      · subst hz'; simp
      · rw [Function.update_of_ne hz', hz, smul_eq_mul, mul_comm, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hz')), one_mul]
    exact hg.differentiableAt.congr_of_eventuallyEq e
  · have e : Function.update (fun z => F z * ((z - s0) ^ j)⁻¹) s0 (g s0) =ᶠ[𝓝 s]
        fun z => F z * ((z - s0) ^ j)⁻¹ := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      rw [Function.update_of_ne hz]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ e
    exact (hF s).mul (((differentiableAt_id.sub_const s0).pow j).inv
      (pow_ne_zero _ (sub_ne_zero.2 hs)))

lemma ord_shift {L R : ℂ → ℂ} (hL : Differentiable ℂ L) (hR : Differentiable ℂ R) (s0 : ℂ) :
    analyticOrderAt (fun s => L (s + 1 / 2) * R s) s0 =
      analyticOrderAt L (1 / 2 + s0) + analyticOrderAt R s0 := by
  have h1 : AnalyticAt ℂ (fun s => L (s + 1 / 2)) s0 :=
    (hL.comp (differentiable_id.add_const _)).analyticAt s0
  have e := analyticOrderAt_mul h1 (hR.analyticAt s0)
  have e2 : analyticOrderAt (L ∘ fun s => s + 1 / 2) s0 = analyticOrderAt L (s0 + 1 / 2) :=
    analyticOrderAt_comp_of_deriv_ne_zero ((differentiable_id.add_const _).analyticAt s0) (by simp)
  have e3 : (fun s => L (s + 1 / 2) * R s) = (fun s => L (s + 1 / 2)) * R := rfl
  rw [e3, e, add_comm (1 / 2 : ℂ) s0]
  congr 1

lemma strip {ς : ℝ} (hς : 0 ≤ ς) {s0 : ℝ} {j : ℕ} {L R G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGe : ∀ s : ℂ, s ≠ (s0 : ℂ) → G s = L (s + 1 / 2) * R s * ((s - (s0 : ℂ)) ^ j)⁻¹)
    (hLb : ∀ a b : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖L s‖ ≤ C * Real.exp (c * |s.im|))
    (hRb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖R s‖ ≤ C) :
    ∃ K, CellEstimates.ExpPolynomialsAndLatticeHeights.Strip (fun s => cexp (s ^ 2) * G s) (-ς) ς K := by
  have hH : Differentiable ℂ (fun s => cexp (s ^ 2) * G s) :=
    ((differentiable_id.pow 2).cexp).mul hG
  obtain ⟨C, c, hC⟩ := hLb (-ς + 1 / 2) (ς + 1 / 2)
  obtain ⟨C2, hC2⟩ := hRb (-ς) ς
  obtain ⟨M, hM, hm⟩ := LocalFactorsTheory.box_bd (f := fun s => cexp (s ^ 2) * G s * (1 + |s.im| : ℝ) ^ 2)
    (hH.continuous.mul (by fun_prop)) (-ς) ς 1
  refine ⟨M + Real.exp (ς ^ 2) * |C| * |C2| * Real.exp ((c + 2) ^ 2 / 2), hH.continuous.continuousOn,
    hH.differentiableOn, fun s h1 h2 => ?_⟩
  rcases le_or_gt |s.im| 1 with h3 | h3
  · have := hm s h1 h2 h3
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · have hs : s ≠ (s0 : ℂ) := fun h => by rw [h] at h3; simp at h3; linarith
    have hi : 1 ≤ ‖s - s0‖ := by
      have := abs_im_le_norm (s - s0); simp at this; linarith
    have b0 : ‖((s - s0) ^ j)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hi)
    have b1 : ‖L (s + 1 / 2)‖ ≤ |C| * Real.exp (c * |s.im|) := by
      have := hC (s + 1 / 2) (by simp; linarith) (by simp; linarith)
      have ei : (s + 1 / 2).im = s.im := by simp
      rw [ei] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have b2 : ‖R s‖ ≤ |C2| := (hC2 s h1 h2).trans (le_abs_self _)
    have b3 : ‖cexp (s ^ 2)‖ ≤ Real.exp (ς ^ 2) * Real.exp (-s.im ^ 2 / 2) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by rw [sq, mul_re]; ring
      rw [this]; nlinarith [sq_nonneg s.im]
    have b4 := LocalFactorsTheory.gauss_bd c |s.im| (abs_nonneg _)
    rw [sq_abs] at b4
    rw [hGe s hs, norm_mul, norm_mul, norm_mul]
    refine le_trans ?_ (le_add_of_nonneg_left hM)
    calc _ ≤ (Real.exp (ς ^ 2) * Real.exp (-s.im ^ 2 / 2)) * ((|C| * Real.exp (c * |s.im|)) * |C2| * 1)
          * (1 + |s.im|) ^ 2 := by gcongr
      _ = Real.exp (ς ^ 2) * |C| * |C2| * (Real.exp (-s.im ^ 2 / 2) * Real.exp (c * |s.im|) * (1 + |s.im|) ^ 2) := by ring
      _ ≤ _ := by gcongr

end Sh

theorem shift36 {ς u s0 : ℝ} {j : ℕ} (hς : 1 < ς) (hs0 : |s0| ≤ 1 / 2) (hu : 0 < u) {L R : ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (hLb : ∀ a b : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖L s‖ ≤ C * Real.exp (c * |s.im|))
    (hR : Differentiable ℂ R) (hRb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖R s‖ ≤ C)
    (hord : (j : ℕ∞) ≤ analyticOrderAt L (1 / 2 + s0) + analyticOrderAt R s0) :
    Integrable (fun τ : ℝ => h0 s0 j (ς + τ * I) * (u : ℂ) ^ (ς + τ * I : ℂ) * L (ς + τ * I + 1 / 2) * R (ς + τ * I)) ∧
    Integrable (fun τ : ℝ => h0 s0 j (-ς + τ * I) * (u : ℂ) ^ (-ς + τ * I : ℂ) * L (-ς + τ * I + 1 / 2) * R (-ς + τ * I)) ∧
    ∫ τ : ℝ, h0 s0 j (ς + τ * I) * (u : ℂ) ^ (ς + τ * I : ℂ) * L (ς + τ * I + 1 / 2) * R (ς + τ * I) =
    ∫ τ : ℝ, h0 s0 j (-ς + τ * I) * (u : ℂ) ^ (-ς + τ * I : ℂ) * L (-ς + τ * I + 1 / 2) * R (-ς + τ * I) := by
  have hF : Differentiable ℂ (fun s => L (s + 1 / 2) * R s) :=
    (hL.comp (differentiable_id.add_const _)).mul hR
  obtain ⟨G, hG, hGe⟩ := Sh.rem hF (s0 := (s0 : ℂ)) (j := j) (by rw [Sh.ord_shift hL hR]; exact_mod_cast hord)
  obtain ⟨K, hK⟩ := Sh.strip (ς := ς) (by linarith) hG hGe hLb hRb
  have hK' := hK.cpow hu
  have hς' : -ς ≤ ς := by linarith
  have hne : ∀ x : ℝ, 1 < |x| → ∀ τ : ℝ, (x + τ * I : ℂ) ≠ s0 := fun x hx τ h => by
    have := congrArg Complex.re h; simp at this
    rw [this] at hx; linarith [abs_le.1 hs0]
  have e : ∀ x : ℝ, 1 < |x| → ∀ τ : ℝ, h0 s0 j (x + τ * I) * (u : ℂ) ^ (x + τ * I : ℂ) * L (x + τ * I + 1 / 2) * R (x + τ * I)
      = (fun s => (u : ℂ) ^ s * (cexp (s ^ 2) * G s)) (x + τ * I) := fun x hx τ => by
    simp only [hGe _ (hne x hx τ), h0]; ring
  have ep : 1 < |ς| := by rw [abs_of_pos (by linarith)]; exact hς
  have en : 1 < |-ς| := by rw [abs_neg]; exact ep
  have fp := funext (e ς ep); have fn := funext (e (-ς) en)
  push_cast at fp fn
  refine ⟨?_, ?_, ?_⟩
  · rw [fp]; exact hK'.line_int hς' le_rfl
  · rw [fn]; have hi := hK'.line_int le_rfl hς'; push_cast at hi; exact hi
  · rw [fp, fn]; have hsh := hK'.shift hς'; push_cast at hsh; exact hsh.symm
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.GlobalOrbitSplitting
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem mem_orb (w : Pl E) : w ∈ (orb w).1 := by simp [orb]
theorem conjPlace_mem_placeOrbit (w : Pl E) : cP w ∈ (orb w).1 := by simp [orb]
theorem S_star (σ0 : Sigma0 ψ n κ) : ∀ w ∈ σ0.S, cP w ∈ σ0.S := by
  classical
  intro w hw
  rcases Finset.mem_union.1 hw with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_union_left _ (by rw [show cP (cP w') = w' from AutomorphyLiftingStatement.cPl_cPl w']; exact hw')
theorem mem_products_SP_iff_not_forall_notMem {v : V E} : v ∈ SectionFamilyProducts.PlacesBelowFinset σ0 ↔ ¬ ∀ w ∈ v.1, w ∉ σ0.S := by
  classical
  simp only [SectionFamilyProducts.PlacesBelowFinset, Finset.mem_image, not_forall, not_not]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, mem_orb w, Finset.mem_union_left _ hw⟩
  · rintro ⟨w, hwv, hwS⟩
    rcases Finset.mem_union.1 hwS with h | h
    · exact ⟨w, h, UnitaryWhittaker.Pl.orb_eq hwv⟩
    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h
      exact ⟨w', hw', UnitaryWhittaker.Pl.orb_eq' (conjPlace_mem_placeOrbit w') hwv⟩
theorem all_S {v : V E} (hv : v ∈ SectionFamilyProducts.PlacesBelowFinset σ0) : ∀ w ∈ v.1, w ∈ σ0.S := by
  classical
  obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.1 hv
  intro w hw
  simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact Finset.mem_union_left _ hw0
  · exact S_star σ0 _ (Finset.mem_union_left _ hw0)
theorem cut_ex (σ0 : Sigma0 ψ n κ) (x : UnitaryLift.AdelicOddUnitary E n) : ∃ y : UnitaryLift.AdelicOddUnitary E n, (∀ w, archimedeanProjection w y = archimedeanProjection w x) ∧
    (∀ v ∈ SectionFamilyProducts.PlacesBelowFinset σ0, pV v y = pV v x) ∧ ∀ v ∉ SectionFamilyProducts.PlacesBelowFinset σ0, pV v y = 1 := by
  have hi := KernelLocalCharacters.semilocalIdempotent_mul_self σ0.S
  have hs := KernelLocalCharacters.star_semilocalIdempotent (S_star σ0)
  refine ⟨KernelLocalCharacters.cut _ hi hs x, fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · exact KernelLocalCharacters.map_cut_of_map_eq_one _ _ (KernelLocalCharacters.complexEval_semilocalIdempotent _ w) x
  · exact KernelLocalCharacters.map_cut_of_map_eq_one _ _ (KernelLocalCharacters.localProj_semilocalIdempotent_eq_one (all_S hv)) x
  · have h : ∀ w ∈ v.1, w ∉ σ0.S := by simpa [mem_products_SP_iff_not_forall_notMem] using hv
    exact KernelLocalCharacters.map_cut_of_map_eq_zero _ _ (KernelLocalCharacters.localProj_semilocalIdempotent_eq_zero (⟨v, h⟩ : RealSubfieldPlacesOutside σ0.S)) x
theorem sph_one {v : V E} {W : LocalOddUnitary n v → ℂ} (h : IsNormalizedSphericalOddUnitary W) {k : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  simp only [rt, one_mul] at this
  rw [this, h.1]
theorem fin_split {F : ∀ v : V E, LocalOddUnitary n v → ℂ} {N : ℕ} {f : LocalSectionFamilies₂ σ0.S n} {sg : ℤ} {ς : ℝ}
    (hF : UnitaryWhittaker.IsLocalFunctionFamily ψ (SectionFamilyProducts.fam σ0 F N f sg ς)) (τ : ℝ) (y : GG n E) (g : UnitaryLift.AdelicOddUnitary E n)
    (hg : ∀ v ∉ SectionFamilyProducts.PlacesBelowFinset σ0, pV v g = pV v (rationalPointsToAdelic₂ y)) :
    ∏ᶠ v, SectionFamilyProducts.fam σ0 F N f sg ς τ v (pV v g) =
      (∏ v ∈ SectionFamilyProducts.PlacesBelowFinset σ0, F v (pV v g)) * UnitaryConverseTheorem.wF ψ N f (sg * ς + τ * I) (rationalPointsToAdelic₂ y) := by
  classical
  set a : V E → ℂ := fun v => SectionFamilyProducts.fam σ0 F N f sg ς τ v (pV v g) with ha
  have hfin : (Function.mulSupport a).Finite := by
    have h1 : {v : V E | ¬ ∀ τ, IsNormalizedSphericalOddUnitary (SectionFamilyProducts.fam σ0 F N f sg ς τ v)}.Finite := hF.sph
    have h2 := (UnitaryConverseTheorem.KD.finite_setOf_pV_not_mem_KG (S := σ0.S) y).image Subtype.val
    refine ((h1.union h2).union (SectionFamilyProducts.PlacesBelowFinset σ0).finite_toSet).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at hc
    obtain ⟨⟨hs, hk⟩, hp⟩ := hc
    have hoff : ∀ w ∈ v.1, w ∉ σ0.S := by simpa [mem_products_SP_iff_not_forall_notMem] using hp
    have hK : pV v (rationalPointsToAdelic₂ y) ∈ OddUnitaryIntegralPoints n v := by
      by_contra hK
      exact hk ⟨⟨v, hoff⟩, hK, rfl⟩
    refine hv ?_
    simp only [ha]
    rw [hg v hp]
    exact sph_one (hs τ) hK
  have hu : (Set.univ \ (↑(SectionFamilyProducts.PlacesBelowFinset σ0) : Set (V E))) = {v | ∀ w ∈ v.1, w ∉ σ0.S} := by
    ext v
    simp [mem_products_SP_iff_not_forall_notMem]
  have key := finprod_mem_mul_sdiff' (f := a) (Set.subset_univ (↑(SectionFamilyProducts.PlacesBelowFinset σ0) : Set (V E))) (by simpa using hfin)
  rw [finprod_mem_univ, finprod_mem_coe_finset, hu] at key
  rw [← key]
  congr 1
  · refine Finset.prod_congr rfl fun v hv => ?_
    simp only [ha, SectionFamilyProducts.fam]
    rw [dif_neg (mem_products_SP_iff_not_forall_notMem.1 hv)]
  · have e2 := finprod_subtype_eq_finprod_cond (f := a) (fun v : V E => ∀ w ∈ v.1, w ∉ σ0.S)
    refine e2.symm.trans ?_
    unfold UnitaryConverseTheorem.wF
    refine finprod_congr fun v => ?_
    simp only [ha, SectionFamilyProducts.fam]
    rw [dif_pos v.2, hg v.1 (fun h => mem_products_SP_iff_not_forall_notMem.1 h v.2)]
end UnitaryConverseTheorem.GlobalOrbitSplitting
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem cut_spec (hPl : UnitaryWhittaker.PlaceDecomposition ψ n) (x : UnitaryLift.AdelicOddUnitary E n) : (∀ w, archimedeanProjection w (cut σ0 x) = archimedeanProjection w x) ∧
    (∀ v ∈ PlacesBelowFinset σ0, pV v (cut σ0 x) = pV v x) ∧ ∀ v ∉ PlacesBelowFinset σ0, pV v (cut σ0 x) = 1 :=
  Classical.epsilon_spec (GlobalOrbitSplitting.cut_ex σ0 x)
theorem glue {κ' : ℝ} (hPl : UnitaryWhittaker.PlaceDecomposition ψ n) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ0 κ') (t : UnitaryWhittaker.ArchimedeanTestVectors σ0) {F : ∀ v : V E, LocalOddUnitary n v → ℂ}
    {N : ℕ} {f : LocalSectionFamilies₂ σ0.S n} {sg : ℤ} {ς : ℝ}
    (hF : UnitaryWhittaker.IsLocalFunctionFamily ψ (fam σ0 F N f sg ς)) {u : ℝ} (hu : 0 < u) (h : ℝ → ℂ) (y : GG n E) (x : UnitaryLift.AdelicOddUnitary E n) :
    wS σ0 t F (rationalPointsToAdelic₂ y * x) * KX ψ f sg ς h N y u =
      t.wI (fam σ0 F N f sg ς) (fun τ => (2 * Real.pi : ℂ)⁻¹ * (h τ * (u : ℂ) ^ (sg * ς + τ * I : ℂ)))
        (rationalPointsToAdelic₂ y * cut σ0 x) := by
  obtain ⟨c1, c2, c3⟩ := cut_spec (σ0 := σ0) hPl x
  have hw : t.w (rationalPointsToAdelic₂ y * cut σ0 x) = t.w (rationalPointsToAdelic₂ y * x) := by
    unfold UnitaryWhittaker.ArchimedeanTestVectors.w
    simp only [map_mul, c1]
  have hP : ∏ v ∈ PlacesBelowFinset σ0, F v (pV v (rationalPointsToAdelic₂ y * cut σ0 x)) = ∏ v ∈ PlacesBelowFinset σ0, F v (pV v (rationalPointsToAdelic₂ y * x)) :=
    Finset.prod_congr rfl fun v hv => by rw [map_mul, map_mul, c2 v hv]
  have hg : ∀ v ∉ PlacesBelowFinset σ0, pV v (rationalPointsToAdelic₂ y * cut σ0 x) = pV v (rationalPointsToAdelic₂ y) := fun v hv => by
    rw [map_mul, c3 v hv, mul_one]
  unfold wS KX UnitaryWhittaker.ArchimedeanTestVectors.wI
  rw [hw]
  have e : ∀ τ : ℝ, (2 * Real.pi : ℂ)⁻¹ * (h τ * (u : ℂ) ^ (sg * ς + τ * I : ℂ)) *
      ∏ᶠ v, fam σ0 F N f sg ς τ v (pV v (rationalPointsToAdelic₂ y * cut σ0 x)) =
      ((2 * Real.pi : ℂ)⁻¹ * ∏ v ∈ PlacesBelowFinset σ0, F v (pV v (rationalPointsToAdelic₂ y * x))) *
        (h τ * (u : ℂ) ^ (sg * ς + τ * I : ℂ) * UnitaryConverseTheorem.wF ψ N f (sg * ς + τ * I) (rationalPointsToAdelic₂ y)) := fun τ => by
    rw [GlobalOrbitSplitting.fin_split hF τ y _ hg, hP]
    ring
  simp only [e]
  rw [integral_const_mul]
  ring
theorem eps_cof (hCSL : CasselmanShalikaFamiliesAll) (hPl : UnitaryWhittaker.PlaceDecomposition ψ n) (hLift : Lift m σ0 ℒ) (hn : 1 ≤ n) {φ : Datum σ0.S n b0}
    {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, ∀ y, eps (φ.F v) (ℒ.at σ v.1) y = 1 := by
  have hOK : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v) := hPl.2.2.2.2.2.2.1
  have h1 : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v.1 :=
    Subtype.val_injective.tendsto_cofinite.eventually (hLift.good σ 𝒲 z hT)
  have h2 : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, IsUnramifiedFamily (φ.F v) := by
    have hB : {w : Pl E | ∃ h : w ∉ σ0.S, ¬ (φ.fam ⟨w, h⟩).Unr}.Finite := by
      have : {w : SymplecticTransfer.Pf E σ0.S | ¬ (φ.fam w).Unr}.Finite := φ.unr
      refine (this.image Subtype.val).subset ?_
      rintro w ⟨h, hw⟩
      exact ⟨⟨w, h⟩, hw, rfl⟩
    refine (UnitaryConverseTheorem.KD.finite_places_below_of_finite (S := σ0.S) hB).eventually_cofinite_notMem.mono fun v hv w => ?_
    by_contra hc
    exact hv ⟨w, v.2 _ w.2, hc⟩
  filter_upwards [h1, h2] with v hg hu y
  obtain ⟨hodd, W, -, t, -, -, hL⟩ := hg
  obtain ⟨χ, hχ, -⟩ := (((hCSL E n v.1 (ψ.at v.1) hn (hOK _) (φ.F v) ⊥) hodd).2 hu).1
  unfold UnitaryLift.eps
  refine Finset.prod_eq_one fun j _ => ?_
  obtain ⟨hc, hk, -⟩ := hL (φ.F v) χ hu hχ j
  rw [hc, hk]
  simp
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FunctionalEquationConstant
open UnitaryLift
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem iso_step {v : V E} (w : Ov v) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
    {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (AdelicSymplecticBasics.Fv E w.1))} {a y : ℂ} (h : IsIsomorphicViaPlace w 𝒲 (ρ.tw a))
    (e : AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ) : IsIsomorphicViaPlace w 𝒲 (ρ.tw (a + y)) := by
  obtain ⟨T, hi, hr, hT⟩ := h
  obtain ⟨e, he⟩ := e
  let e' : ρ.Y ≃ₗ[ℂ] ρ.Y := e
  let T' : ρ.Y →ₗ[ℂ] (LocalOddUnitary n v → ℂ) := T
  refine ⟨T' ∘ₗ (e' : ρ.Y →ₗ[ℂ] ρ.Y), hi.comp e'.injective, ?_, fun g u => ?_⟩
  · have : LinearMap.range (T' ∘ₗ (e' : ρ.Y →ₗ[ℂ] ρ.Y)) = LinearMap.range T' := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨e'.symm u, by simp⟩
    exact this.trans hr
  · have h1 := he (toGL w g) u
    have h2 := hT g (e' u)
    have c0 : ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ≠ 0 := by
      simpa using (Matrix.GeneralLinearGroup.det (toGL w g)).ne_zero
    have h3 : (ρ.tw (a + y)).π (toGL w g) u =
        ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ a • (ρ.tw y).π (toGL w g) u := by
      show ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ (a + y) • ρ.π (toGL w g) u =
        ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ a • ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ y • ρ.π (toGL w g) u
      rw [Complex.cpow_add _ _ c0, mul_smul]
    show T' (e' ((ρ.tw (a + y)).π (toGL w g) u)) = SymplecticTransfer.rt g (T' (e' u))
    have h4 : e' ((ρ.tw y).π (toGL w g) u) = ρ.π (toGL w g) (e' u) := h1
    have m1 : ∀ (c : ℂ) (X : ρ.Y), T' (e' (c • X)) = c • T' (e' X) := fun c X => by simp
    have m2 : ∀ (c : ℂ) (X : ρ.Y), T' (c • X) = c • T' X := fun c X => by simp
    rw [h3]
    refine (m1 _ _).trans ?_
    refine (congrArg (fun t => (((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ a) • T' t) h4).trans ?_
    refine (m2 _ _).symm.trans ?_
    exact h2
open Classical in
theorem inT_update_add_of_twist_iso {m : BorelRadicalQuotientMeasure E n} {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) {w : Pl E} (hw : w ∈ σ0.S1) {y : ℂ}
    (hy : AutomorphicRepresentationsGL.IsIsomorphicRep ((σ0.τ0 w).tw y) (σ0.τ0 w)) : InT m σ0 σ 𝒲 (Function.update z w (z w + y)) := by
  obtain ⟨a, b, c, d, e⟩ := hT
  refine ⟨a, b, c, d, fun u hu => ?_⟩
  by_cases h : u = w
  · subst h
    rw [Function.update_self]
    exact iso_step _ (e u hu) hy
  · rw [Function.update_of_ne h]
    exact e u hu
theorem twistConstant_ne_zero (k : Pl E → ℤ) (z : Pl E → ℂ) : monomialTwistFactor σ0 k z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w _ => by
    have : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
    simp [Complex.cpow_eq_zero_iff, this]
open Classical in
theorem twistConstant_update_add (k : Pl E → ℤ) (z : Pl E → ℂ) {w : Pl E} (hw : w ∈ σ0.S1) (y : ℂ) :
    monomialTwistFactor σ0 k (Function.update z w (z w + y)) = monomialTwistFactor σ0 k z * (SymplecticTransfer.qv w : ℂ) ^ (-(k w * y)) := by
  have q : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  unfold monomialTwistFactor
  rw [← Finset.mul_prod_erase _ _ hw, ← Finset.mul_prod_erase σ0.S1 _ hw, Function.update_self]
  have e : ∏ x ∈ σ0.S1.erase w, ((SymplecticTransfer.qv x : ℝ) : ℂ) ^ (-((k x : ℂ) * Function.update z w (z w + y) x)) =
      ∏ x ∈ σ0.S1.erase w, ((SymplecticTransfer.qv x : ℝ) : ℂ) ^ (-((k x : ℂ) * z x)) :=
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [e]
  have : -((k w : ℂ) * (z w + y)) = -((k w : ℂ) * z w) + -((k w : ℂ) * y) := by ring
  rw [this, Complex.cpow_add _ _ q]
  ring
theorem const_aux {r g x y u v : ℂ} (e1 : r = g * x * u * v) (e2 : r = g * y * u * v) (hr : r ≠ 0) : x = y := by
  have h : g * u * v ≠ 0 := fun h0 => hr (by rw [e1]; linear_combination x * h0)
  exact mul_right_cancel₀ h (by linear_combination e2 - e1)
theorem functional_equation_constant_unique (hLift : Lift m σ0 ℒ) {φ : Datum σ0.S n b0} {g : ℂ → ℂ} {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z)
    {A B : ℂ} {L L' : ℂ → ℂ} (hL : UnitaryLift.EntireFunctionalEquation ℒ φ σ (fun s => g s * A) L) (hL' : UnitaryLift.EntireFunctionalEquation ℒ φ σ (fun s => g s * B) L') :
    A = B := by
  obtain ⟨d, -, h⟩ := hL
  obtain ⟨d', -, h'⟩ := hL'
  have nb : {s : ℂ | b0 + 2 < s.re} ∈ 𝓝 ((b0 + 3 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
  have eL : L = L' := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((b0 + 3 : ℝ) : ℂ)) (fun z _ => d.analyticAt z)
    (fun z _ => d'.analyticAt z) (by
      filter_upwards [nb] with s hs
      have hs' : b0 + 2 ≤ s.re := le_of_lt hs
      rw [(h s hs').1, (h' s hs').1])
  subst eL
  have n0 : L ((b0 + 2 : ℝ) : ℂ) ≠ 0 := by
    have hs : b0 + 2 ≤ (((b0 + 2 : ℝ) : ℂ)).re := by simp
    rw [(h _ hs).1]
    exact euler_ne hLift hT hs
  obtain ⟨s, hs, hn⟩ : ∃ s : ℂ, b0 + 2 ≤ s.re ∧ L (1 - s) ≠ 0 := by
    by_contra hc
    push Not at hc
    have d2 : Differentiable ℂ fun s => L (1 - s) := d.comp ((differentiable_const _).sub differentiable_id)
    have e0 : (fun s => L (1 - s)) = fun _ => 0 :=
      AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((b0 + 3 : ℝ) : ℂ)) (fun z _ => d2.analyticAt z)
        (fun z _ => analyticAt_const) (by
          filter_upwards [nb] with s hs
          exact hc s (le_of_lt hs))
    have := congrFun e0 (1 - ((b0 + 2 : ℝ) : ℂ))
    simp only [sub_sub_cancel] at this
    exact n0 this
  exact const_aux (h s hs).2 (h' s hs).2 hn
end UnitaryConverseTheorem.FunctionalEquationConstant
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem qv_cpow_eq_one_of_twist_iso (hLift : Lift m σ0 ℒ) {φ : Datum σ0.S n b0} {g : ℂ → ℂ} {k : Pl E → ℤ}
    (hN : IsNiceWithTwistFactor m σ0 ℒ φ g k) (pk : LocalPack m σ0 φ) {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) :
    ∀ w ∈ σ0.S1, ∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep ((σ0.τ0 w).tw y) (σ0.τ0 w) → (SymplecticTransfer.qv w : ℂ) ^ (-((k w - pk.k w) * y)) = 1 := by
  classical
  intro w hw y hy
  have q : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  have hT' := FunctionalEquationConstant.inT_update_add_of_twist_iso hT hw hy
  have cancel : ∀ k' : Pl E → ℤ, monomialTwistFactor σ0 k' z = monomialTwistFactor σ0 k' (Function.update z w (z w + y)) →
      ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-((k' w : ℂ) * y)) = 1 := fun k' e => by
    rw [FunctionalEquationConstant.twistConstant_update_add k' z hw y] at e
    exact (mul_right_eq_self₀.1 e.symm).resolve_right (FunctionalEquationConstant.twistConstant_ne_zero k' z)
  have q1 := cancel pk.k ((pk.hc σ 𝒲 z hT).2.symm.trans (pk.hc σ 𝒲 _ hT').2)
  obtain ⟨L, hL⟩ := hN σ 𝒲 z hT
  obtain ⟨L', hL'⟩ := hN σ 𝒲 _ hT'
  have q2 := cancel k (FunctionalEquationConstant.functional_equation_constant_unique hLift hT hL hL')
  have e : -(((k w : ℂ) - (pk.k w : ℂ)) * y) = -((k w : ℂ) * y) + ((pk.k w : ℂ) * y) := by ring
  have q3 : ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ ((pk.k w : ℂ) * y) = 1 := by
    have := Complex.cpow_neg ((SymplecticTransfer.qv w : ℝ) : ℂ) ((pk.k w : ℂ) * y)
    rw [q1] at this
    exact inv_eq_one.1 this.symm
  rw [e, Complex.cpow_add _ _ q, q2, q3, one_mul]
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.InverseLFactorBounds
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
section loc
variable {v : V E} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v)
theorem iLd_cont {y : ℝ → ZZ 𝔉} (hy : ∀ j, Continuous fun τ => y τ j) :
    Continuous fun τ => iLd 𝔉 ℓ (y τ) := by
  unfold UnitaryLift.iLd
  refine continuous_finsetProd _ fun j _ => (lf 𝔉 ℓ j).Pd.continuous.comp ?_
  exact Continuous.const_cpow (hy j).neg (Or.inl (ofReal_ne_zero.2 (residueCard_pos₃ _).ne'))
theorem eps_cont {y : ℝ → ZZ 𝔉} (hy : ∀ j, Continuous fun τ => y τ j) :
    Continuous fun τ => UnitaryLift.eps 𝔉 ℓ (y τ) := by
  unfold UnitaryLift.eps
  refine continuous_finsetProd _ fun j _ => continuous_const.mul ?_
  exact Continuous.const_cpow (continuous_const.mul (hy j)).neg (Or.inl (ofReal_ne_zero.2 (residueCard_pos₃ _).ne'))
theorem eps_norm {y y' : ZZ 𝔉} (h : ∀ j, (y j).re = (y' j).re) : ‖UnitaryLift.eps 𝔉 ℓ y‖ = ‖UnitaryLift.eps 𝔉 ℓ y'‖ := by
  unfold UnitaryLift.eps
  rw [norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _), norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _)]
  simp [h j]
theorem eps_ne (hc : ∀ j, (lf 𝔉 ℓ j).c ≠ 0) (y : ZZ 𝔉) : UnitaryLift.eps 𝔉 ℓ y ≠ 0 := by
  unfold UnitaryLift.eps
  refine Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (hc j) ?_
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => (ofReal_ne_zero.2 (residueCard_pos₃ _).ne') h.1
end loc
theorem exp_arith {R M d y : ℝ} (hR : R ≤ M) (hR0 : 0 ≤ R) (hd : 0 ≤ d) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    Real.exp (R * (d * y)) - 1 ≤ M * d * Real.exp (M * d) * y := by
  have hM : 0 ≤ M := hR0.trans hR
  have t0 : 0 ≤ M * d * y := by positivity
  have t1 : Real.exp (R * (d * y)) ≤ Real.exp (M * d * y) := by rw [mul_assoc]; gcongr
  have t2 : Real.exp (M * d * y) ≤ Real.exp (M * d) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) y1)
  have t3 := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (M * d * y)) (Real.exp_pos (M * d * y)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at t3
  nlinarith [mul_le_mul_of_nonneg_left t2 t0]
theorem iLd_near (hLift : Lift m σ0 ℒ) (φ : Datum σ0.S n b0) {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) :
    ∃ C : ℝ, ∀ (v : RealSubfieldPlacesOutside σ0.S) (s : ℂ), b0 + 5 / 2 ≤ s.re →
      iLd (φ.F v) (ℒ.at σ v.1) (fun j => s - φ.Z v j) ≠ 0 ∧
      ‖iLd (φ.F v) (ℒ.at σ v.1) (fun j => s - φ.Z v j) - 1‖ ≤ C * residueCardAbove v.1 ^ (-2 : ℝ) := by
  refine ⟨((2 * n : ℕ) : ℝ) * (((2 * n + 1) * n : ℕ) : ℝ) * Real.exp (((2 * n : ℕ) : ℝ) * (((2 * n + 1) * n : ℕ) : ℝ)),
    fun v s hs => ?_⟩
  have hq : 1 < residueCardAbove v.1 := one_lt_residueCard₇ _
  have hq0 : 0 < residueCardAbove v.1 := by linarith
  have y0 : 0 ≤ residueCardAbove v.1 ^ (-2 : ℝ) := (Real.rpow_pos_of_pos hq0 _).le
  have y1 : residueCardAbove v.1 ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  have h1 : ∀ j : FamilyBlockIndex (φ.F v), (lf (φ.F v) (ℒ.at σ v.1) j).Pd.eval ((qv j.1.1 : ℂ) ^ (-(s - φ.Z v j))) ≠ 0 ∧
      ‖(lf (φ.F v) (ℒ.at σ v.1) j).Pd.eval ((qv j.1.1 : ℂ) ^ (-(s - φ.Z v j))) - 1‖ ≤
        Real.exp ((((2 * n + 1) * n : ℕ) : ℝ) * residueCardAbove v.1 ^ (-2 : ℝ)) - 1 := fun j => by
    obtain ⟨e0, hd, hr⟩ := (hLift.basic σ 𝒲 z hT j.1.1 (φ.F v j.1).β j.2 ((φ.F v j.1).δ j.2)).2
      (lf (φ.F v) (ℒ.at σ v.1) j).Pd (Or.inr rfl)
    have hc : Fintype.card ((φ.F v j.1).β.B j.2) ≤ n := by
      simpa using Fintype.card_subtype_le (fun a => (φ.F v j.1).β.blk a = j.2)
    refine SymplecticTransfer.AbstractUnfolding.poly_near e0 (hd.trans (Nat.mul_le_mul_left _ hc)) y0 y1 fun r hr' => ?_
    have hb := φ.bd (v.pf j.1) j.2
    have hz : (φ.Z v j).re ≤ b0 := (le_abs_self _).trans hb
    have e1 : qv j.1.1 = residueCardAbove v.1 := UnitaryConverseTheorem.UnitaryConverseAssembly.qv_eq_qE_of_over j.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr r hr') y0)
    rw [norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _), e1, ← Real.rpow_add hq0]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    simp only [neg_re, sub_re]
    linarith
  have h2 : iLd (φ.F v) (ℒ.at σ v.1) (fun j => s - φ.Z v j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => (h1 j).1
  refine ⟨h2, (SymplecticTransfer.AbstractUnfolding.norm_multiset_prod_sub_one_le _ (A := (((2 * n + 1) * n : ℕ) : ℝ) * residueCardAbove v.1 ^ (-2 : ℝ)) fun a ha => ?_).trans ?_⟩
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ha
    exact (h1 j).2
  have hcard : Fintype.card (FamilyBlockIndex (φ.F v)) ≤ 2 * n := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ n fun w _ => ?_).trans ?_
    · simpa using Fintype.card_le_of_surjective _ (φ.F v w).β.surj
    · simpa [mul_comm] using Nat.mul_le_mul_right n (UnitaryLift.UnipotentQuotientIntegral₂.card_placesOver_le_two v.1)
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ]
  exact exp_arith (by exact_mod_cast hcard) (by positivity) (by positivity) y0 y1.le
end UnitaryConverseTheorem.InverseLFactorBounds
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem gam_line (hLift : Lift m σ0 ℒ) (hb0 : 0 ≤ b0) {ς : ℝ} (hς : b0 + 2 ≤ ς) {φ : Datum σ0.S n b0} {g : ℂ → ℂ}
    {k : Pl E → ℤ} {σ 𝒲 z L} (hT : InT m σ0 σ 𝒲 z) (hFE : EntireFunctionalEquation ℒ φ σ (fun s => g s * monomialTwistFactor σ0 k z) L)
    (heps : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, ∀ y, UnitaryLift.eps (φ.F v) (ℒ.at σ v.1) y = 1) :
    Continuous (fun τ : ℝ => g (1 / 2 + ς - τ * I)) ∧
      ∃ C c : ℝ, ∀ τ : ℝ, ‖g (1 / 2 + ς - τ * I)‖ ≤ C * Real.exp (c * |τ|) := by
  classical
  obtain ⟨hLd, hLb, hEq⟩ := hFE
  obtain ⟨C, hC⟩ := InverseLFactorBounds.iLd_near hLift φ hT
  have hre : ∀ τ : ℝ, b0 + 5 / 2 ≤ ((1 / 2 + ς - τ * I : ℂ)).re := fun τ => by
    simp; linarith
  have hre2 : ∀ τ : ℝ, b0 + 2 ≤ ((1 / 2 + ς - τ * I : ℂ)).re := fun τ => by linarith [hre τ]
  set a : RealSubfieldPlacesOutside σ0.S → ℝ → ℂ := fun v τ => iLd (φ.F v) (ℒ.at σ v.1) (fun j => (1 / 2 + ς - τ * I : ℂ) - φ.Z v j) with ha
  set u : RealSubfieldPlacesOutside σ0.S → ℝ := fun v => C * residueCardAbove v.1 ^ (-2 : ℝ) with hu
  have hus : Summable u := (UnitaryLift.summable_subtype_placeAboveCard_rpow_neg _ one_lt_two).mul_left C
  have hac : ∀ v, Continuous (a v) := fun v => InverseLFactorBounds.iLd_cont _ _ fun j => by fun_prop
  have hnear : ∀ v τ, ‖a v τ - 1‖ ≤ u v := fun v τ => (hC v _ (hre τ)).2
  have hinv := fun τ => SymplecticTransfer.AbstractUnfolding.hasProd_inv hus (fun v => hnear v τ) (fun v => (hC v _ (hre τ)).1)
  set A : ℝ → ℂ := fun τ => ∏' v, a v τ with hA
  have hAc : Continuous A := by
    have h1 := Summable.hasProdLocallyUniformlyOn_one_add (K := (Set.univ : Set ℝ))
      (f := fun v τ => a v τ - 1) isOpen_univ hus (.of_forall fun v τ _ => hnear v τ)
      fun v => ((hac v).sub continuous_const).continuousOn
    simp only [add_sub_cancel] at h1
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h1
    exact continuousOn_univ.1 (h1.continuousOn (.of_forall fun S =>
      (continuous_finsetProd _ fun v _ => hac v).continuousOn))
  obtain ⟨K, hK⟩ := SymplecticTransfer.AbstractUnfolding.prod_bdd (B := fun v : RealSubfieldPlacesOutside σ0.S => 1 + |u v|)
      (fun v => by positivity) hus.abs (.of_forall fun _ => le_rfl)
  have hAb : ∀ τ, ‖A τ‖ ≤ K := fun τ => by
    refine le_of_tendsto' (Filter.Tendsto.norm (hinv τ).1.hasProd) fun S => ?_
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_).trans (hK S)
    have := norm_add_le (1 : ℂ) (a v τ - 1)
    rw [add_sub_cancel, norm_one] at this
    linarith [hnear v τ, le_abs_self (u v)]
  set T : Finset (RealSubfieldPlacesOutside σ0.S) := (Filter.eventually_cofinite.1 heps).toFinset with hTd
  set P : ℝ → ℂ := fun τ => ∏ v ∈ T, UnitaryLift.eps (φ.F v) (ℒ.at σ v.1)
    (fun j => 1 - (1 / 2 + ς - τ * I : ℂ) + φ.Z v j) with hP
  have hPe : ∀ τ : ℝ, (∏ᶠ v, UnitaryLift.eps (φ.F v) (ℒ.at σ v.1) fun j => 1 - (1 / 2 + ς - τ * I : ℂ) + φ.Z v j) = P τ :=
    fun τ => finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 fun hc => hv (hc _))
  have hc : ∀ v (j : FamilyBlockIndex (φ.F v)), (lf (φ.F v) (ℒ.at σ v.1) j).c ≠ 0 := fun v j =>
    (hLift.basic σ 𝒲 z hT j.1.1 _ j.2 _).1
  have hP0 : ∀ τ, P τ ≠ 0 := fun τ => Finset.prod_ne_zero_iff.2 fun v _ => InverseLFactorBounds.eps_ne _ _ (hc v) _
  have hPc : Continuous P := continuous_finsetProd _ fun v _ => InverseLFactorBounds.eps_cont _ _ fun j => by fun_prop
  have hPn : ∀ τ, ‖P τ‖ = ‖P 0‖ := fun τ => by
    simp only [hP, norm_prod]
    exact Finset.prod_congr rfl fun v _ => InverseLFactorBounds.eps_norm _ _ fun j => by simp
  have ht : monomialTwistFactor σ0 k z ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => ofReal_ne_zero.2 (residueCard_pos₃ _).ne' h.1
  have key : ∀ τ : ℝ, g (1 / 2 + ς - τ * I) = L (1 - (1 / 2 + ς - τ * I)) * A τ / (monomialTwistFactor σ0 k z * P τ) := fun τ => by
    have e2 : (∏' v, (iLd (φ.F v) (ℒ.at σ v.1) fun j => (1 / 2 + ς - τ * I : ℂ) - φ.Z v j)⁻¹) = (A τ)⁻¹ :=
      (hinv τ).2.2.tprod_eq
    have e : L (1 - (1 / 2 + ς - τ * I)) = (g (1 / 2 + ς - τ * I) * monomialTwistFactor σ0 k z) * P τ * (A τ)⁻¹ := by
      have e := (hEq _ (hre2 τ)).2
      rw [hPe τ, e2] at e
      exact e
    have hA0 : A τ ≠ 0 := (hinv τ).2.1
    have hP1 := hP0 τ
    rw [e]
    field_simp
  have hLc : Continuous fun τ : ℝ => L (1 - (1 / 2 + ς - τ * I)) := hLd.continuous.comp (by fun_prop)
  refine ⟨?_, ?_⟩
  · simp only [key]
    exact (hLc.mul hAc).div (continuous_const.mul hPc) fun τ => mul_ne_zero ht (hP0 τ)
  obtain ⟨C', c, hB⟩ := hLb (1 / 2 - ς) (1 / 2 - ς)
  have hD : 0 < ‖monomialTwistFactor σ0 k z‖ * ‖P 0‖ := mul_pos (norm_pos_iff.2 ht) (norm_pos_iff.2 (hP0 0))
  refine ⟨C' * K / (‖monomialTwistFactor σ0 k z‖ * ‖P 0‖), c, fun τ => ?_⟩
  have him : (1 - (1 / 2 + ς - τ * I : ℂ)).im = τ := by simp
  have hr : (1 - (1 / 2 + ς - τ * I : ℂ)).re = 1 / 2 - ς := by
    simp; ring
  have hb := hB (1 - (1 / 2 + ς - τ * I)) hr.ge hr.le
  rw [him] at hb
  rw [key, norm_div, norm_mul, norm_mul, hPn τ, div_le_iff₀ hD]
  calc ‖L (1 - (1 / 2 + ς - τ * I))‖ * ‖A τ‖ ≤ (C' * Real.exp (c * |τ|)) * K :=
        mul_le_mul hb (hAb τ) (norm_nonneg _) ((norm_nonneg _).trans hb)
    _ = C' * K / (‖monomialTwistFactor σ0 k z‖ * ‖P 0‖) * Real.exp (c * |τ|) * (‖monomialTwistFactor σ0 k z‖ * ‖P 0‖) := by
        have h1 := norm_ne_zero_iff.2 ht
        have h2 := norm_ne_zero_iff.2 (hP0 0)
        field_simp
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem famOn {F : ∀ v : V E, LocalOddUnitary n v → ℂ} {N : ℕ} {f : LocalSectionFamilies₂ σ0.S n} {sg : ℤ} {ς τ : ℝ} {v : V E}
    (hv : ∀ w ∈ v.1, w ∉ σ0.S) :
    fam σ0 F N f sg ς τ v = sectionWhittakerIntegral (ψ.at v) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) (f ⟨v, hv⟩ (sg * ς + τ * I))) := by
  funext g; simp only [fam, dif_pos hv]
theorem famOff {F : ∀ v : V E, LocalOddUnitary n v → ℂ} {N : ℕ} {f : LocalSectionFamilies₂ σ0.S n} {sg : ℤ} {ς τ : ℝ} {v : V E}
    (hv : ¬ ∀ w ∈ v.1, w ∉ σ0.S) : fam (ψ := ψ) σ0 F N f sg ς τ v = F v := by
  funext g; simp only [fam, dif_neg hv]
theorem iL_shift_ne_zero_and_norm_inv_sub_one_le (hLift : Lift m σ0 ℒ) {φ : Datum σ0.S n b0} {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) {s : ℂ}
    (hs : b0 + 2 ≤ s.re) (v : RealSubfieldPlacesOutside σ0.S) :
    UnitaryLift.iL (φ.F v) (ℒ.at σ v.1) (fun j => s + φ.Z v j) ≠ 0 ∧
      ‖(UnitaryLift.iL (φ.F v) (ℒ.at σ v.1) fun j => s + φ.Z v j)⁻¹ - 1‖ ≤ FunctionalEquationConstant.cK n * residueCardAbove v.1 ^ (-3 / 2 : ℝ) := by
  refine FunctionalEquationConstant.iL_ne_zero_and_norm_inv_sub_one_le _ _ _ (fun j => ?_) fun j => ?_
  · have h2 := (abs_le.1 (φ.bd (v.pf j.1) j.2)).1
    have e : (φ.Z v j).re = (φ.z (v.pf j.1) j.2).re := rfl
    simp only [Complex.add_re]
    linarith
  · obtain ⟨a, b, c⟩ := (hLift.basic σ 𝒲 z hT j.1.1 ((φ.F v) j.1).β j.2 (((φ.F v) j.1).δ j.2)).2 _
      (Set.mem_insert _ _)
    refine ⟨a, b.trans (Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))), fun x hx => ?_⟩
    rw [← qv_placeOver_eq_qE j.1]
    exact c x hx
theorem euler_L (hLift : Lift m σ0 ℒ) {φ : Datum σ0.S n b0} {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) {g L : ℂ → ℂ}
    (hFE : EntireFunctionalEquation ℒ φ σ g L) {s : ℂ} (hs : b0 + 2 ≤ s.re) :
    HasProd (fun v : RealSubfieldPlacesOutside σ0.S => (UnitaryLift.iL (φ.F v) (ℒ.at σ v.1) fun j => s + φ.Z v j)⁻¹) (L s) := by
  have h := SymplecticTransfer.AbstractUnfolding.hasProd_inv (UnitaryConverseAssembly.summable_residueCardAbove_rpow_neg_three_halves.mul_left (FunctionalEquationConstant.cK n)) (fun v => (iL_shift_ne_zero_and_norm_inv_sub_one_le hLift (φ := φ) hT hs v).2)
    fun v => inv_ne_zero (iL_shift_ne_zero_and_norm_inv_sub_one_le hLift (φ := φ) hT hs v).1
  rw [((hFE.2.2 s hs).1)]
  exact h.1.hasProd
theorem hasProd_dual_eulerFactors (hLift : Lift m σ0 ℒ) {φ : Datum σ0.S n b0} {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) {s : ℂ}
    (hs : b0 + 5 / 2 ≤ s.re) : (∀ v : RealSubfieldPlacesOutside σ0.S, UnitaryLift.iLd (φ.F v) (ℒ.at σ v.1) (fun j => s - φ.Z v j) ≠ 0) ∧
    HasProd (fun v : RealSubfieldPlacesOutside σ0.S => (UnitaryLift.iLd (φ.F v) (ℒ.at σ v.1) fun j => s - φ.Z v j)⁻¹)
      (∏' v : RealSubfieldPlacesOutside σ0.S, (UnitaryLift.iLd (φ.F v) (ℒ.at σ v.1) fun j => s - φ.Z v j)⁻¹) := by
  obtain ⟨C, hC⟩ := InverseLFactorBounds.iLd_near hLift φ hT
  have hb : ∀ v : RealSubfieldPlacesOutside σ0.S, ‖UnitaryLift.iLd (φ.F v) (ℒ.at σ v.1) (fun j => s - φ.Z v j) - 1‖ ≤ |C| * residueCardAbove v.1 ^ (-3 / 2 : ℝ) :=
    fun v => by
      refine (hC v s hs).2.trans (mul_le_mul (le_abs_self C) ?_ (Real.rpow_pos_of_pos (residueCardAbove_pos₂ v.1) _).le (abs_nonneg C))
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_placeResidueCard v.1).le (by norm_num)
  have h := SymplecticTransfer.AbstractUnfolding.hasProd_inv (UnitaryConverseAssembly.summable_residueCardAbove_rpow_neg_three_halves.mul_left |C|) hb fun v => (hC v s hs).1
  exact ⟨fun v => (hC v s hs).1, (Multipliable.hasProd ⟨_, h.2.2⟩)⟩
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem hasProd_local_zeta_family (hLift : Lift m σ0 ℒ) (hb0 : 0 ≤ b0) {ς : ℝ} (hς : b0 + n + 2 ≤ ς)
    {φ : Datum σ0.S n b0} (pk : LocalPack m σ0 φ) {ξ : LocalFunctionFamilies σ0.S n} (d : pk.AdmissibleSectionData ℒ ξ) {N : ℕ} {FA : ∀ v : V E, LocalOddUnitary n v → ℂ}
    {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) {L g' : ℂ → ℂ} (hFE : EntireFunctionalEquation ℒ φ σ g' L)
    (W : ∀ v : V E, LocalOddUnitary n v → ℂ) {S' : Finset (RealSubfieldPlacesOutside σ0.S)} {c : RealSubfieldPlacesOutside σ0.S → ℝ} {R : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ}
    (hoff : ∀ v ∉ S', c v = 1 ∧ R v = 1)
    (hZId : ∀ v, ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (d.fA v) (d.fB v)
      (subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) (R v))
    (hZA : ∀ v (s : ℂ), s.re = ς → OddUnitaryWhittakerIntegral (W v.1) (sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (d.fA v s))) =
      c v * EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) (d.fA v s)) (τ : ℝ) :
    HasProd (fun v => OddUnitaryWhittakerIntegral (W v) (fam σ0 FA N d.fA 1 ς τ v))
      ((∏ v ∈ PlacesBelowFinset σ0, OddUnitaryWhittakerIntegral (W v) (FA v)) * (∏ v ∈ S', (c v : ℂ) * R v (ς + τ * I)) *
        (∏' v, pk.ℓA v (ς + τ * I))⁻¹ * L (ς + τ * I + 1 / 2)) := by
  classical
  set s : ℂ := ς + τ * I with hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hre : s.re = ς := by simp [hs]
  have hs1 : ((1 : ℤ) : ℂ) * ς + τ * I = s := by simp [hs]
  obtain ⟨Cl, hCl⟩ := pk.hA.2.2
  have hl : b0 + 1 < ((1 : ℤ) : ℝ) * s.re := by simp only [Int.cast_one, one_mul, hre]; linarith
  have hℓ := SymplecticTransfer.AbstractUnfolding.hasProd_inv (UnitaryConverseAssembly.summable_residueCardAbove_rpow_neg_three_halves.mul_left Cl) (fun v => (hCl v s hl).2) fun v => (hCl v s hl).1
  have hs2 : b0 + 2 ≤ (s + 1 / 2).re := by simp only [Complex.add_re, hre]; norm_num; linarith
  have hLv := euler_L hLift hT hFE hs2
  have h1 : HasProd (fun v : V E => if v ∈ PlacesBelowFinset σ0 then OddUnitaryWhittakerIntegral (W v) (FA v) else 1) (∏ v ∈ PlacesBelowFinset σ0, OddUnitaryWhittakerIntegral (W v) (FA v)) := by
    have h1' : HasProd (fun v : V E => if v ∈ PlacesBelowFinset σ0 then OddUnitaryWhittakerIntegral (W v) (FA v) else 1)
        (∏ v ∈ PlacesBelowFinset σ0, if v ∈ PlacesBelowFinset σ0 then OddUnitaryWhittakerIntegral (W v) (FA v) else 1) := hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
    rwa [Finset.prod_congr rfl fun v hv => if_pos hv] at h1'
  have h2 : HasProd (fun v : RealSubfieldPlacesOutside σ0.S => (c v : ℂ) * R v s) (∏ v ∈ S', (c v : ℂ) * R v s) :=
    hasProd_prod_of_ne_finset_one fun v hv => by rw [(hoff v hv).1, (hoff v hv).2]; simp
  have H := ((h1.mul (hasProd_ext1 h2)).mul (hasProd_ext1 hℓ.2.2)).mul (hasProd_ext1 hLv)
  refine (congrArg (fun F => HasProd F _) (funext fun v => ?_)).mpr H
  by_cases hv : ∀ w ∈ v.1, w ∉ σ0.S
  · have hv' : v ∉ PlacesBelowFinset σ0 := fun h => (mem_SP_iff_not_forall_notMem.1 h) hv
    simp only [ext1, dif_pos hv, if_neg hv', one_mul]
    rw [famOn hv, hs1, hZA ⟨v, hv⟩ s hre]
    have e := (hZId ⟨v, hv⟩).1 s (by linarith)
    have n1 := (hCl ⟨v, hv⟩ s hl).1
    have n2 := (iL_shift_ne_zero_and_norm_inv_sub_one_le hLift (φ := φ) hT hs2 ⟨v, hv⟩).1
    rw [← e]
    generalize EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v N) (W v)) (d.fA ⟨v, hv⟩ s) = X at *
    generalize pk.ℓA ⟨v, hv⟩ s = l at *
    generalize UnitaryLift.iL _ _ (fun j => s + 1 / 2 + φ.Z ⟨v, hv⟩ j) = i at *
    field_simp
  · have hv' : v ∈ PlacesBelowFinset σ0 := mem_SP_iff_not_forall_notMem.2 hv
    simp only [ext1, dif_neg hv, if_pos hv', mul_one]
    rw [famOff hv]
theorem hasProd_local_zeta_dual_family (hLift : Lift m σ0 ℒ) (hb0 : 0 ≤ b0) {ς : ℝ} (hς : b0 + n + 2 ≤ ς)
    {φ : Datum σ0.S n b0} (pk : LocalPack m σ0 φ) {ξ : LocalFunctionFamilies σ0.S n} (d : pk.AdmissibleSectionData ℒ ξ) {N : ℕ} {FB : ∀ v : V E, LocalOddUnitary n v → ℂ}
    {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z)
    (heps : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, ∀ y, eps (φ.F v) (ℒ.at σ v.1) y = 1)
    (W : ∀ v : V E, LocalOddUnitary n v → ℂ) {S' : Finset (RealSubfieldPlacesOutside σ0.S)} {c : RealSubfieldPlacesOutside σ0.S → ℝ} {R : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ}
    (hoff : ∀ v ∉ S', c v = 1 ∧ R v = 1)
    (hZId : ∀ v, ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (d.fA v) (d.fB v)
      (subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) (R v))
    (hZB : ∀ v (s : ℂ), s.re = -ς → OddUnitaryWhittakerIntegral (W v.1) (sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (d.fB v s))) =
      c v * EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) (d.fB v s)) (τ : ℝ) :
    HasProd (fun v => OddUnitaryWhittakerIntegral (W v) (fam σ0 FB N d.fB (-1) ς τ v))
      ((∏ v ∈ PlacesBelowFinset σ0, OddUnitaryWhittakerIntegral (W v) (FB v)) * (∏ v ∈ S', (c v : ℂ) * R v (-ς + τ * I)) *
        (∏' v, pk.ℓB v (-ς + τ * I))⁻¹ *
        (∏' v : RealSubfieldPlacesOutside σ0.S, (UnitaryLift.iLd (φ.F v) (ℒ.at σ v.1) fun j => 1 / 2 - (-ς + τ * I) - φ.Z v j)⁻¹) *
        (∏ᶠ v, pk.c σ v) * ∏ᶠ v, UnitaryLift.eps (φ.F v) (ℒ.at σ v.1) (fun j => -ς + τ * I + 1 / 2 + φ.Z v j)) := by
  classical
  set s : ℂ := -ς + τ * I with hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hre : s.re = -ς := by simp [hs]
  have hs1 : ((-1 : ℤ) : ℂ) * ς + τ * I = s := by simp [hs]
  obtain ⟨Cl, hCl⟩ := pk.hB.2.2
  have hl : b0 + 1 < ((-1 : ℤ) : ℝ) * s.re := by simp only [Int.cast_neg, Int.cast_one, hre]; linarith
  have hℓ := SymplecticTransfer.AbstractUnfolding.hasProd_inv (UnitaryConverseAssembly.summable_residueCardAbove_rpow_neg_three_halves.mul_left Cl) (fun v => (hCl v s hl).2) fun v => (hCl v s hl).1
  have hs2 : b0 + 5 / 2 ≤ (1 / 2 - s).re := by simp only [Complex.sub_re, hre]; norm_num; linarith
  obtain ⟨hd0, hLd⟩ := hasProd_dual_eulerFactors hLift (φ := φ) hT hs2
  have h1 : HasProd (fun v : V E => if v ∈ PlacesBelowFinset σ0 then OddUnitaryWhittakerIntegral (W v) (FB v) else 1) (∏ v ∈ PlacesBelowFinset σ0, OddUnitaryWhittakerIntegral (W v) (FB v)) := by
    have h1' : HasProd (fun v : V E => if v ∈ PlacesBelowFinset σ0 then OddUnitaryWhittakerIntegral (W v) (FB v) else 1)
        (∏ v ∈ PlacesBelowFinset σ0, if v ∈ PlacesBelowFinset σ0 then OddUnitaryWhittakerIntegral (W v) (FB v) else 1) := hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
    rwa [Finset.prod_congr rfl fun v hv => if_pos hv] at h1'
  have h2 : HasProd (fun v : RealSubfieldPlacesOutside σ0.S => (c v : ℂ) * R v s) (∏ v ∈ S', (c v : ℂ) * R v s) :=
    hasProd_prod_of_ne_finset_one fun v hv => by rw [(hoff v hv).1, (hoff v hv).2]; simp
  have hc5 := hasProd_fin (f := fun v => pk.c σ v)
    ((pk.hc σ 𝒲 z hT).1.mono fun v h => by simpa using h)
  have hc6 := hasProd_fin (f := fun v : RealSubfieldPlacesOutside σ0.S => UnitaryLift.eps (φ.F v) (ℒ.at σ v.1) (fun j => s + 1 / 2 + φ.Z v j))
    (heps.mono fun v h => by simpa using h _)
  have H := (((((h1.mul (hasProd_ext1 h2)).mul (hasProd_ext1 hℓ.2.2)).mul (hasProd_ext1 hLd)).mul
    (hasProd_ext1 hc5)).mul (hasProd_ext1 hc6))
  refine (congrArg (fun F => HasProd F _) (funext fun v => ?_)).mpr H
  by_cases hv : ∀ w ∈ v.1, w ∉ σ0.S
  · have hv' : v ∉ PlacesBelowFinset σ0 := fun h => (mem_SP_iff_not_forall_notMem.1 h) hv
    simp only [ext1, dif_pos hv, if_neg hv', one_mul]
    rw [famOn hv, hs1, hZB ⟨v, hv⟩ s hre]
    have e := (hZId ⟨v, hv⟩).2 s (by linarith)
    have n1 := (hCl ⟨v, hv⟩ s hl).1
    have n2 := hd0 ⟨v, hv⟩
    have e2 : EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v N) (W v)) (d.fB ⟨v, hv⟩ s) = pk.c σ ⟨v, hv⟩ *
        UnitaryLift.eps (φ.F ⟨v, hv⟩) (ℒ.at σ v) (fun j => s + 1 / 2 + φ.Z ⟨v, hv⟩ j) * R ⟨v, hv⟩ s *
        (pk.ℓB ⟨v, hv⟩ s)⁻¹ * (UnitaryLift.iLd (φ.F ⟨v, hv⟩) (ℒ.at σ v) fun j => 1 / 2 - s - φ.Z ⟨v, hv⟩ j)⁻¹ := by
      rw [← e]
      generalize EvenUnitaryZetaIntegral (subgroupAverage (PrincipalCongruenceOddUnitary n v N) (W v)) (d.fB ⟨v, hv⟩ s) = X at *
      generalize pk.ℓB ⟨v, hv⟩ s = l at *
      generalize UnitaryLift.iLd _ _ (fun j => 1 / 2 - s - φ.Z ⟨v, hv⟩ j) = i at *
      field_simp
    rw [e2]; ring
  · have hv' : v ∈ PlacesBelowFinset σ0 := mem_SP_iff_not_forall_notMem.2 hv
    simp only [ext1, dif_neg hv, if_pos hv', mul_one]
    rw [famOff hv]
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem ord_prod {ι : Type} (S : Finset ι) {R : ι → ℂ → ℂ} (hR : ∀ v, Differentiable ℂ (R v)) (s0 : ℂ) :
    analyticOrderAt (fun s => ∏ v ∈ S, R v s) s0 = ∑ v ∈ S, analyticOrderAt (R v) s0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have e : (fun s => R a s * ∏ v ∈ S, R v s) = R a * fun s => ∏ v ∈ S, R v s := rfl
    rw [e, analyticOrderAt_mul ((hR a).analyticAt s0)
      ((Differentiable.fun_finsetProd fun v _ => hR v).analyticAt s0), ih]
theorem bdd_prod {ι : Type} (S : Finset ι) {R : ι → ℂ → ℂ} (hR : ∀ v, LocalFactorsTheory.BddStrips (R v)) :
    ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖∏ v ∈ S, R v s‖ ≤ C := by
  intro a b
  choose C hC using fun v => hR v a b
  refine ⟨∏ v ∈ S, max (C v) 0, fun s h1 h2 => ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => (hC v s h1 h2).trans (le_max_left _ _)
theorem ord_le {ι : Type} [DecidableEq ι] (T S : Finset ι) {R : ι → ℂ → ℂ} (hR1 : ∀ v ∉ S, R v = 1) (s0 : ℂ) :
    ∑ v ∈ T, analyticOrderAt (R v) s0 ≤ ∑ v ∈ S, analyticOrderAt (R v) s0 := by
  have e : ∑ v ∈ T, analyticOrderAt (R v) s0 = ∑ v ∈ T ∩ S, analyticOrderAt (R v) s0 := by
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hv' => ?_).symm
    have : v ∉ S := fun h => hv' (Finset.mem_inter.2 ⟨hv, h⟩)
    rw [hR1 v this]
    exact analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
  rw [e]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem ell_ne {S : Finset (Pl E)} {T : Finset (RealSubfieldPlacesOutside S)} {sg : ℤ} {ℓ : RealSubfieldPlacesOutside S → ℂ → ℂ} (h : SymFac T b0 sg ℓ) {s : ℂ}
    (hs : b0 + 1 < sg * s.re) : ∏' v, ℓ v s ≠ 0 := by
  obtain ⟨C, hC⟩ := h.2.2
  exact (SymplecticTransfer.AbstractUnfolding.hasProd_inv (UnitaryConverseAssembly.summable_residueCardAbove_rpow_neg_three_halves.mul_left C) (fun v => (hC v s hs).2) fun v => (hC v s hs).1).2.1
theorem contour_integral_local_factor_identity (hExt : ExtensionByZeroAll) (hn : 1 ≤ n) (hOK : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v)) (hLift : Lift m σ0 ℒ) (hb0 : 0 ≤ b0) {ς : ℝ}
    (hς : b0 + n + 2 ≤ ς) {φ : Datum σ0.S n b0} {g : ℂ → ℂ} {k : Pl E → ℤ} (pk : LocalPack m σ0 φ)
    {ξ : LocalFunctionFamilies σ0.S n} (d : pk.AdmissibleSectionData ℒ ξ) {s0 : ℝ} {j : ℕ} (hs0 : |s0| ≤ 1 / 2) (hOrd : Ord d g k s0 j) {N : ℕ}
    (hN : N ≠ 0) (hNA : Lvl b0 1 d.fA N) (hNB : Lvl b0 (-1) d.fB N) {u : ℝ} (hu : 0 < u)
    {FA FB : ∀ v : V E, LocalOddUnitary n v → ℂ} {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) (hNice : IsNiceWithTwistFactor m σ0 ℒ φ g k)
    (heps : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, ∀ y, eps (φ.F v) (ℒ.at σ v.1) y = 1)
    (hZG : ∀ w ∈ σ0.S1, ∀ W ∈ 𝒲 (orb w),
      OddUnitaryWhittakerIntegral W (FB (orb w)) = (SymplecticTransfer.qv w : ℂ) ^ (-(((k - pk.k) w : ℤ) * z w)) * OddUnitaryWhittakerIntegral W (FA (orb w)))
    (W : ∀ v : V E, LocalOddUnitary n v → ℂ) (hW : IsPureTensorOddUnitary 𝒲 W) (hWb : ∀ v, ∃ C, ∀ g, ‖W v g‖ ≤ C) :
    ∫ τ : ℝ, (2 * Real.pi : ℂ)⁻¹ * ((h0 s0 j (ς + τ * I) * ∏' v, pk.ℓA v (ς + τ * I)) *
        (u : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * I : ℂ)) * ∏' v, OddUnitaryWhittakerIntegral (W v) (fam σ0 FA N d.fA 1 ς τ v) =
    ∫ τ : ℝ, (2 * Real.pi : ℂ)⁻¹ * ((h0 s0 j (-ς + τ * I) * g (1 / 2 + ς - τ * I) * ∏' v, pk.ℓB v (-ς + τ * I)) *
        (u : ℂ) ^ (((-1 : ℤ) : ℂ) * ς + τ * I : ℂ)) * ∏' v, OddUnitaryWhittakerIntegral (W v) (fam σ0 FB N d.fB (-1) ς τ v) := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨S', c, R, hRd, hoff, hZId, hZA, hZB⟩ :=
    exists_local_zeta_data hExt hn hOK hb0 (ς := ς) (by linarith) pk d hN hNA hNB hT W hW hWb
  obtain ⟨L, hFE⟩ := hNice σ 𝒲 z hT
  set K1 := ∏ v ∈ PlacesBelowFinset σ0, OddUnitaryWhittakerIntegral (W v) (FA v) with hK1
  set C0 : ℂ := ∏ v ∈ S', (c v : ℂ) with hC0
  set Rt : ℂ → ℂ := fun s => ∏ v ∈ S', R v s with hRt'
  have hRt : ∀ s, ∏ v ∈ S', (c v : ℂ) * R v s = C0 * Rt s := fun s => Finset.prod_mul_distrib
  have hord : (j : ℕ∞) ≤ analyticOrderAt L (1 / 2 + s0) + analyticOrderAt Rt s0 := by
    have h := hOrd σ 𝒲 z L hT hFE (fun v => subgroupAverage (PrincipalCongruenceOddUnitary n v.1 N) (W v.1)) R
      fun v => ⟨(hZId v).1, (hRd v).1, (hZId v).2⟩
    rw [hRt', ord_prod S' (fun v => (hRd v).1)]
    exact h.trans (add_le_add le_rfl (ord_le pk.T S' (fun v hv => (hoff v hv).2) _))
  obtain ⟨-, -, hsh⟩ := shift36 (ς := ς) (by linarith) hs0 hu hFE.1 hFE.2.1
    (Differentiable.fun_finsetProd fun v _ => (hRd v).1) (bdd_prod S' fun v => (hRd v).2) hord
  have eA : ∀ τ : ℝ, (2 * Real.pi : ℂ)⁻¹ * ((h0 s0 j (ς + τ * I) * ∏' v, pk.ℓA v (ς + τ * I)) *
        (u : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * I : ℂ)) * ∏' v, OddUnitaryWhittakerIntegral (W v) (fam σ0 FA N d.fA 1 ς τ v) =
      (2 * Real.pi : ℂ)⁻¹ * (K1 * C0) * (h0 s0 j (ς + τ * I) * (u : ℂ) ^ (ς + τ * I : ℂ) *
        L (ς + τ * I + 1 / 2) * Rt (ς + τ * I)) := by
    intro τ
    rw [(hasProd_local_zeta_family hLift hb0 hς pk d hT hFE W hoff (fun v => (hZId v).2) hZA τ).tprod_eq, hRt]
    have hre : (ς + τ * I : ℂ).re = ς := by simp
    have hl : ∏' v, pk.ℓA v (ς + τ * I) ≠ 0 := ell_ne pk.hA (by rw [Int.cast_one, one_mul, hre]; linarith)
    have e1 : ((1 : ℤ) : ℂ) * ς + τ * I = ς + τ * I := by simp
    rw [e1]
    generalize ∏' v, pk.ℓA v (ς + τ * I) = P at hl ⊢
    generalize L (ς + τ * I + 1 / 2) = a
    generalize Rt (ς + τ * I) = b
    field_simp
    rw [hK1]; ring
  have eB : ∀ τ : ℝ, (2 * Real.pi : ℂ)⁻¹ * ((h0 s0 j (-ς + τ * I) * g (1 / 2 + ς - τ * I) *
        ∏' v, pk.ℓB v (-ς + τ * I)) * (u : ℂ) ^ (((-1 : ℤ) : ℂ) * ς + τ * I : ℂ)) *
        ∏' v, OddUnitaryWhittakerIntegral (W v) (fam σ0 FB N d.fB (-1) ς τ v) =
      (2 * Real.pi : ℂ)⁻¹ * (K1 * C0) * (h0 s0 j (-ς + τ * I) * (u : ℂ) ^ (-ς + τ * I : ℂ) *
        L (-ς + τ * I + 1 / 2) * Rt (-ς + τ * I)) := by
    intro τ
    rw [(hasProd_local_zeta_dual_family hLift hb0 hς pk d hT heps W hoff (fun v => (hZId v).2) hZB τ).tprod_eq, hRt]
    set s : ℂ := -ς + τ * I with hs
    have hre : s.re = -ς := by simp [hs]
    have hl : ∏' v, pk.ℓB v s ≠ 0 := ell_ne pk.hB (by rw [Int.cast_neg, Int.cast_one, hre]; linarith)
    have e0 : ((-1 : ℤ) : ℂ) * ς + τ * I = s := by simp [hs]
    have hK : ∏ v ∈ PlacesBelowFinset σ0, OddUnitaryWhittakerIntegral (W v) (FB v) =
        (∏ w ∈ σ0.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(((k - pk.k) w : ℤ) * z w))) * K1 := by
      rw [hK1, PlacesBelowFinset, Finset.prod_image (fun a ha b hb h => orb_inj ha hb h),
        Finset.prod_image (fun a ha b hb h => orb_inj ha hb h), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w hw => hZG w hw _ (hW.1 _)
    have hc : ∏ᶠ v, pk.c σ v = monomialTwistFactor σ0 pk.k z := (pk.hc σ 𝒲 z hT).2
    have hs' : b0 + 2 ≤ (1 / 2 - s).re := by simp only [Complex.sub_re, hre]; norm_num; linarith
    have hfe := (hFE.2.2 (1 / 2 - s) hs').2
    have e1 : (1 : ℂ) - (1 / 2 - s) = s + 1 / 2 := by ring
    have e2 : (∏ᶠ v : RealSubfieldPlacesOutside σ0.S, eps (φ.F v) (ℒ.at σ v.1) (fun j => 1 - (1 / 2 - s) + φ.Z v j)) =
        ∏ᶠ v : RealSubfieldPlacesOutside σ0.S, eps (φ.F v) (ℒ.at σ v.1) (fun j => s + 1 / 2 + φ.Z v j) := by
      congr 1; funext v; congr 1; funext j; ring
    have e3 : g (1 / 2 + ς - τ * I) = g (1 / 2 - s) := by congr 1; rw [hs]; ring
    have htw : (∏ w ∈ σ0.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(((k - pk.k) w : ℤ) * z w))) * monomialTwistFactor σ0 pk.k z = monomialTwistFactor σ0 k z := by
      simp only [UnitaryLift.monomialTwistFactor, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ w).ne')]
      congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
    rw [e1] at hfe
    rw [e0, hK, hc, e3, hfe, ← htw]
    clear_value K1 C0 Rt
    dsimp only
    generalize ∏' v, pk.ℓB v s = P at hl ⊢
    generalize (∏' v : RealSubfieldPlacesOutside σ0.S, (UnitaryLift.iLd (φ.F v) (ℒ.at σ v.1) fun j => 1 / 2 - s - φ.Z v j)⁻¹) = a
    generalize ∏ᶠ v : RealSubfieldPlacesOutside σ0.S, eps (φ.F v) (ℒ.at σ v.1) (fun j => s + 1 / 2 + φ.Z v j) = b
    generalize Rt s = r
    generalize h0 s0 j s = h
    generalize g (1 / 2 - s) = gg
    generalize (u : ℂ) ^ s = U
    generalize monomialTwistFactor σ0 pk.k z = t
    generalize ∏ w ∈ σ0.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(((k - pk.k) w : ℤ) * z w)) = T1
    have hP : P * P⁻¹ = 1 := mul_inv_cancel₀ hl
    linear_combination ((2 * (Real.pi : ℂ))⁻¹ * h * gg * U * T1 * K1 * C0 * r * a * t * b) * hP
  rw [integral_congr_ae (Eventually.of_forall eA), integral_congr_ae (Eventually.of_forall eB),
    integral_const_mul, integral_const_mul, hsh]
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ}
theorem gauss_exp (x : ℝ) {u : ℝ} (hu : 0 < u) {G : ℝ → ℂ} (hg : Measurable G) {C c : ℝ}
    (h : ∀ τ, ‖G τ‖ ≤ C * Real.exp (c * |τ|)) : Integrable fun τ : ℝ =>
      Complex.exp ((x + τ * I) ^ 2) * (u : ℂ) ^ (x + τ * I : ℂ) * G τ := by
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (u ^ x * (|C| * Real.exp (x ^ 2 + c ^ 2 / 2)))).mono' ((Continuous.measurable
      (Continuous.mul (by fun_prop) (Continuous.const_cpow (by fun_prop) (Or.inl hu')))).mul
      hg).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
  have h2 : ‖G τ‖ ≤ |C| * Real.exp (c * |τ|) :=
    (h τ).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have h3 : Real.exp (x ^ 2 - τ ^ 2) * Real.exp (c * |τ|) ≤
      Real.exp (x ^ 2 + c ^ 2 / 2) * Real.exp (-(1 / 2) * τ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (|τ| - c), sq_abs τ])
  have h4 : (((x : ℂ) + τ * Complex.I) ^ 2).re = x ^ 2 - τ ^ 2 := by simp [sq]
  rw [norm_mul, norm_mul, Complex.norm_exp, h4, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  calc _ ≤ Real.exp (x ^ 2 - τ ^ 2) * u ^ x * (|C| * Real.exp (c * |τ|)) := by gcongr
    _ = u ^ x * |C| * (Real.exp (x ^ 2 - τ ^ 2) * Real.exp (c * |τ|)) := by ring
    _ ≤ u ^ x * |C| * (Real.exp (x ^ 2 + c ^ 2 / 2) * Real.exp (-(1 / 2) * τ ^ 2)) := by gcongr
    _ = _ := by ring
theorem continuous_bounded_tprod_vertical {S : Finset (Pl E)} {T : Finset (RealSubfieldPlacesOutside S)} {sg : ℤ} {ℓ : RealSubfieldPlacesOutside S → ℂ → ℂ} (h : SymFac T b0 sg ℓ) {x : ℝ}
    (hx : b0 + 1 < sg * x) : Continuous (fun τ : ℝ => ∏' v, ℓ v (x + τ * I)) ∧
      ∃ K, ∀ τ : ℝ, ‖∏' v, ℓ v (x + τ * I)‖ ≤ K := by
  obtain ⟨C, hC⟩ := h.2.2
  have hm : ∀ τ : ℝ, b0 + 1 < sg * ((x : ℂ) + τ * I).re := fun τ => by simpa using hx
  obtain ⟨c1, -, c3⟩ := SymplecticTransfer.HeightCountXiIntegral.tprod_continuous_ne_zero_norm_le (UnitaryConverseAssembly.summable_residueCardAbove_rpow_neg_three_halves.mul_left C) (l := fun v (τ : ℝ) => ℓ v (x + τ * I))
    (fun v => (h.2.1 v).continuousOn.comp_continuous (by fun_prop) hm) (fun v τ => (hC v _ (hm τ)).2)
    fun v τ => (hC v _ (hm τ)).1
  exact ⟨c1, _, c3⟩
theorem pole_bd {ς s0 : ℝ} (hς : 3 / 2 ≤ ς) (hs0 : |s0| ≤ 1 / 2) {x : ℝ} (hx : x = ς ∨ x = -ς) (j : ℕ) (τ : ℝ) :
    ((x : ℂ) + τ * I - s0) ^ j ≠ 0 ∧ ‖(((x : ℂ) + τ * I - s0) ^ j)⁻¹‖ ≤ 1 := by
  have h1 : 1 ≤ ‖(x : ℂ) + τ * I - s0‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : ((x : ℂ) + τ * I - s0).re = x - s0 := by simp
    rw [this]
    rcases hx with rfl | rfl <;> rw [abs_le] at hs0 <;> [rw [abs_of_pos (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
  have h2 : 1 ≤ ‖((x : ℂ) + τ * I - s0) ^ j‖ := by rw [norm_pow]; exact one_le_pow₀ h1
  refine ⟨fun e => by rw [e, norm_zero] at h2; linarith, ?_⟩
  rw [norm_inv]; exact inv_le_one_of_one_le₀ h2
theorem int_line {ς s0 u : ℝ} (hς : 3 / 2 ≤ ς) (hs0 : |s0| ≤ 1 / 2) (hu : 0 < u) (j : ℕ) {x : ℝ}
    (hx : x = ς ∨ x = -ς) {G : ℝ → ℂ} (hG : Continuous G) {C c : ℝ} (hGb : ∀ τ, ‖G τ‖ ≤ C * Real.exp (c * |τ|)) :
    Integrable (fun τ : ℝ => (2 * Real.pi : ℂ)⁻¹ * (h0 s0 j (x + τ * I) * G τ * (u : ℂ) ^ (x + τ * I : ℂ))) := by
  have hp := fun τ => pole_bd hς hs0 hx j τ
  have hc : Continuous fun τ : ℝ => (((x : ℂ) + τ * I - s0) ^ j)⁻¹ * G τ :=
    ((by fun_prop : Continuous fun τ : ℝ => ((x : ℂ) + τ * I - s0) ^ j).inv₀ fun τ => (hp τ).1).mul hG
  have hb : ∀ τ : ℝ, ‖(((x : ℂ) + τ * I - s0) ^ j)⁻¹ * G τ‖ ≤ C * Real.exp (c * |τ|) := fun τ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp τ).2).trans (hGb τ)
  refine ((gauss_exp x hu hc.measurable hb).const_mul (2 * Real.pi : ℂ)⁻¹).congr (ae_of_all _ fun τ => ?_)
  simp only [h0]
  ring
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.LocalSectionFamily
open UnitaryLift SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem quotientNorm_lt_top_of_compact_support {ψ : Psi v} {F : LocalOddUnitary n v → ℂ} (hs : FSmooth F)
    (he : ∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, F (x * g) = semilocalAddChar₂ ψ (UnitaryLift.whittakerArgument x) * F g)
    (hc : ∃ C, IsCompact C ∧ ∀ g, F g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ C) :
    doubleCosetNormIntegral (OddUnitaryBorelRadical n (SemilocalCompletion v)) (OddUnitaryIntegralPoints n v) F < ⊤ := by
  classical
  obtain ⟨C, hC, hsupp⟩ := hc
  have hN : IsClosed (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) := isClosed_unitaryUnipotentRadical _
  have ho : IsOpen (OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v)) := isOpen_oddIntegralSubgroup
  have hk : IsCompact (OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v)) := isCompact_oddIntegralSubgroup
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun i : LocalOddUnitary n v => (fun y => i⁻¹ * y) ⁻¹' (OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v)))
    (fun i => ho.preimage (continuous_const_mul _)) (fun c _ => Set.mem_iUnion.2 ⟨c, by simp [(OddUnitaryIntegralPoints n v).one_mem]⟩)
  have hcont := SectionFamilyProducts.continuous_of_fSmooth hs
  have hM : ∀ i : T, ∃ M : ℝ, ∀ k ∈ OddUnitaryIntegralPoints n v, ‖F (i.1 * k)‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (hk.image (continuous_const_mul i.1)).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨M, fun k hk' => hM _ ⟨k, hk', rfl⟩⟩
  choose M hM using hM
  have hsp : ∀ g, (∃ k ∈ OddUnitaryIntegralPoints n v, F (g * k) ≠ 0) → ∃ i : T, ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∃ k ∈ OddUnitaryIntegralPoints n v, g = x * i.1 * k := by
    rintro g ⟨k, hk', hne⟩
    obtain ⟨x, hx, hxc⟩ := hsupp _ hne
    have := hT hxc
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at this
    obtain ⟨i, hi, hik⟩ := this
    refine ⟨⟨i, hi⟩, x, hx, i⁻¹ * (x⁻¹ * (g * k)) * k⁻¹, (OddUnitaryIntegralPoints n v).mul_mem hik ((OddUnitaryIntegralPoints n v).inv_mem hk'), ?_⟩
    group
  have hle := UnitaryLift.UnipotentQuotientIntegral₂.quotientNorm_le_tsum_cells hN ho hk inferInstance (t := fun i : T => i.1) (F := F)
    (b := fun i => (doubleCosetVolume (OddUnitaryBorelRadical n (SemilocalCompletion v)) (OddUnitaryIntegralPoints n v) i.1)⁻¹ * ENNReal.ofReal (M i))
    (fun x hx g => by rw [he x hx, norm_mul, norm_semilocalAddChar, one_mul]) hsp
    (fun i k hk' => by gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM i k hk'))
  refine hle.trans_lt ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (doubleCosetVolume_ne_zero hN ho hk _))) ENNReal.ofReal_lt_top
end UnitaryConverseTheorem.LocalSectionFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.LocalSectionFamily
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E}
  {σ0 : Sigma0 ψ n κ}
theorem fam_on {F : ∀ v : V E, LocalOddUnitary n v → ℂ} {N : ℕ} {f : LocalSectionFamilies₂ σ0.S n} {sg : ℤ} {ς τ : ℝ} {v : V E}
    (h : ¬ ∀ w ∈ v.1, w ∉ σ0.S) : SectionFamilyProducts.fam σ0 F N f sg ς τ v = F v := by
  funext g; simp [SectionFamilyProducts.fam, h]
theorem fam_off {F : ∀ v : V E, LocalOddUnitary n v → ℂ} {N : ℕ} {f : LocalSectionFamilies₂ σ0.S n} {sg : ℤ} {ς τ : ℝ} {v : V E}
    (h : ∀ w ∈ v.1, w ∉ σ0.S) : SectionFamilyProducts.fam σ0 F N f sg ς τ v =
      sectionWhittakerIntegral (ψ.at v) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) (f ⟨v, h⟩ (sg * ς + τ * I))) := by
  funext g; unfold SectionFamilyProducts.fam; exact dif_pos h
theorem re_line {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) (ς τ : ℝ) : (sg : ℝ) * ((sg : ℂ) * ς + τ * I).re = ς := by
  rcases hsg with rfl | rfl <;> simp
theorem open_stab {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J : Subgroup G}
    (hJ : IsOpen (J : Set G)) {w : ℝ → G → X} (h : ∀ j ∈ J, ∀ τ, rt j (w τ) = w τ) :
    IsOpen {k : G | ∀ τ, rt k (w τ) = w τ} := by
  rw [isOpen_iff_mem_nhds]
  intro k hk
  have : (fun x => k⁻¹ * x) ⁻¹' (J : Set G) ∈ 𝓝 k :=
    (continuous_const_mul k⁻¹).continuousAt.preimage_mem_nhds (by simpa using hJ.mem_nhds J.one_mem)
  filter_upwards [this] with x hx τ
  have e : x = k * (k⁻¹ * x) := by group
  rw [e, SectionFamilyProducts.rightTranslate_mul₄, h _ hx τ, hk τ]
theorem lsec' (hOK : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v)) {P : ∀ v : RealSubfieldPlacesOutside σ0.S, Submodule ℂ (FnL n v.1)} {sg : ℤ} {f : LocalSectionFamilies₂ σ0.S n}
    (hf : ∀ v, HolSec (P v) b0 sg (f v)) (hW : ∀ v, ∀ W ∈ P v, WhL (ψ.at v.1) W)
    {N : ℕ} (hN : Lvl b0 sg f N) (h2 : 2 ∣ N) (v : RealSubfieldPlacesOutside σ0.S) {s : ℂ} (hs : b0 + 1 < sg * s.re) :
    IsWhittakerSectionOfLevel (ψ.at v.1) (sg * s) (f v s) N where
  ok := hOK v.1
  triv w x hx := ψ.triv w.1 x hx
  sec := ⟨fun _ => Submodule.mem_top, ((hf v).1 s hs).2.1, ((hf v).1 s hs).2.2⟩
  wh x := hW v _ (((hf v).1 s hs).1 x)
  two := h2
  ne := hN.1
  lvl := hN.2 v s hs
theorem section_family_isFw (hTL : UnitaryConverseTheorem.LocalSectionProperties) (hE : ExtensionByZeroAll) (hn : 1 ≤ n) (hOK : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v)) (hOdd : ∀ᶠ v in cofinite, Odd (ψ.at v))
    {P : ∀ v : RealSubfieldPlacesOutside σ0.S, Submodule ℂ (FnL n v.1)} (hP : ∀ v, ∀ W ∈ P v, WhL (ψ.at v.1) W)
    {F : ∀ v : V E, LocalOddUnitary n v → ℂ} (hF : ∀ v, (¬ ∀ w ∈ v.1, w ∉ σ0.S) → FSmooth (F v) ∧
      (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, F v (x * g) = semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument x) * F v g) ∧
      ∃ C, IsCompact C ∧ ∀ g, F v g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ C)
    (hcusp : ∃ (v : V E), (¬ ∀ w ∈ v.1, w ∉ σ0.S) ∧ ∃ m0 : LocalOddUnitary n v → ℂ, IsLocallyConstant m0 ∧ HasCompactSupport m0 ∧
      (∀ g, ∫ x, m0 x * F v (g * x) ∂haarAny _ = F v g) ∧ ∀ j, 1 ≤ j → j ≤ n →
        ∀ ν : Measure (UnitaryLift.UQ n j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m0 (x * u.1 * y) ∂ν = 0)
    {f : LocalSectionFamilies₂ σ0.S n} {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) {ς : ℝ} (hς : b0 + n + 1 < ς) (hb0 : 0 ≤ b0)
    (hf : ∀ v, HolSec (P v) b0 sg (f v)) (hsph : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, SphSec b0 sg (f v))
    {N : ℕ} (h2 : 2 ∣ N) (hN : Lvl b0 sg f N) :
    UnitaryWhittaker.IsLocalFunctionFamily ψ (SectionFamilyProducts.fam σ0 F N f sg ς) := by
  have hline : ∀ τ : ℝ, b0 + 1 < sg * ((sg : ℂ) * ς + τ * I).re := fun τ => by
    rw [re_line hsg]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hls : ∀ (v : RealSubfieldPlacesOutside σ0.S) (τ : ℝ), IsWhittakerSectionOfLevel (ψ.at v.1) (sg * ((sg : ℂ) * ς + τ * I)) (f v ((sg : ℂ) * ς + τ * I)) N :=
    fun v τ => lsec' hOK hf hP hN h2 v (hline τ)
  have hinv : ∀ (v : RealSubfieldPlacesOutside σ0.S) (τ : ℝ), ∀ j ∈ PrincipalCongruenceOddUnitary n v.1 N, rt j (sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v ((sg : ℂ) * ς + τ * I)))) =
      sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v ((sg : ℂ) * ς + τ * I))) := fun v τ => by
    obtain ⟨cJ, -, -, hA, -⟩ := hE E n v.1 (ψ.at v.1) hn (hOK v.1) (PrincipalCongruenceOddUnitary n v.1 N) (UnitaryLift.isOpen_oddUnitaryCongruenceSubgroup hN.1) (UnitaryLift.oddUnitaryCongruenceSubgroup_le N)
    exact (hA (P v) _ _ ((hf v).1 _ (hline τ)) (hP v) (hN.2 v _ (hline τ))).2.2.2.1
  have hN1 : ∀ᶠ v : V E in cofinite, ∀ w : Ov v, ‖(N : Fv E w.1)‖ = 1 := (ev_V (P := fun w => ‖(N : Fv E w)‖ = 1)).1 (Filter.eventually_cofinite.2
    ((KD.unit_cof (x := (N : E)) (Nat.cast_ne_zero.2 hN.1)).subset fun w hw => by
      rw [Set.mem_ofPred_eq, KD.natCast_eq_toCompletion] at hw; exact hw))
  have hsph' : ∀ᶠ v : V E in cofinite, ∀ h : (∀ w ∈ v.1, w ∉ σ0.S), SphSec b0 sg (f ⟨v, h⟩) :=
    eventually_of_eventually_placesOutside (hsph.mono fun v hv h => hv)
  refine ⟨fun v g => ?_, fun v => ?_, fun τ v x hx g => ?_, ?_, ?_, ?_⟩
  · by_cases h : ∀ w ∈ v.1, w ∉ σ0.S
    · simp only [fam_off h]
      exact (hTL E n v (ψ.at v) hn).2.2 (fun τ => sg * ((sg : ℂ) * ς + τ * I)) (fun τ => f ⟨v, h⟩ ((sg : ℂ) * ς + τ * I)) N
        (fun τ => hls ⟨v, h⟩ τ) (by fun_prop)
        (fun x a => ((hf ⟨v, h⟩).2.1 x a).continuousOn.comp_continuous (by fun_prop) fun τ => hline τ) g
    · simp only [fam_on h]; exact continuous_const
  · by_cases h : ∀ w ∈ v.1, w ∉ σ0.S
    · simp only [fam_off h]
      exact open_stab (UnitaryLift.isOpen_oddUnitaryCongruenceSubgroup hN.1) fun j hj τ => hinv ⟨v, h⟩ τ j hj
    · simp only [fam_on h, forall_const]; exact (hF v h).1
  · by_cases h : ∀ w ∈ v.1, w ∉ σ0.S
    · simp only [fam_off h]
      exact ((hTL E n v (ψ.at v) hn).1 _ _ N (hls ⟨v, h⟩ τ)).1 x hx g
    · simp only [fam_on h]; exact (hF v h).2.1 x hx g
  · filter_upwards [ev_off σ0.S, hOdd, hN1, hsph'] with v hoff hodd hv1 hs
    intro τ
    rw [fam_off hoff]
    obtain ⟨W0, hW1, -, -, hW⟩ := hs hoff
    have hk : ∀ k ∈ EvenUnitaryIntegralPoints n v, f ⟨v, hoff⟩ ((sg : ℂ) * ς + τ * I) k 1 = 1 := fun k hk => by
      rw [hW _ (hline τ) k hk, hW1]
    have h1g := ((hTL E n v (ψ.at v) hn).1 _ _ N (hls ⟨v, hoff⟩ τ)).2.2.1 hodd hv1 hk
    refine ⟨h1g 1 (one_mem _), fun k hk' => ?_⟩
    rw [← UnitaryLift.KN_eq_oddIntegralSubgroup_of_norm_eq_one hv1] at hk'
    exact hinv ⟨v, hoff⟩ τ k hk'
  · have hB : ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ B : ℝ, (Odd (ψ.at v.1) → (∀ w : Ov v.1, ‖(N : Fv E w.1)‖ = 1) → SphSec b0 sg (f v) →
        B ≤ 1 + Cst n * residueCardAbove v.1 ^ (-3 / 2 : ℝ)) ∧ ∀ τ : ℝ, doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v.1)
          (sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v ((sg : ℂ) * ς + τ * I)))) ≤ ENNReal.ofReal B := fun v => by
      obtain ⟨cJ, -, -, -, hB⟩ := hE E n v.1 (ψ.at v.1) hn (hOK v.1) (PrincipalCongruenceOddUnitary n v.1 N) (UnitaryLift.isOpen_oddUnitaryCongruenceSubgroup hN.1) (UnitaryLift.oddUnitaryCongruenceSubgroup_le N)
      obtain ⟨B, h1, h2⟩ := hB (P v) b0 sg (f v) ς hsg hb0 hς (hP v) (hf v) (hN.2 v)
      exact ⟨B, fun ho hv1 hs => h1 (UnitaryLift.KN_eq_oddIntegralSubgroup_of_norm_eq_one hv1) ho hs, fun τ => (h2 _ (re_line hsg ς τ)).1⟩
    choose Bo hBo1 hBo2 using hB
    have hS : ∀ v : V E, (¬ ∀ w ∈ v.1, w ∉ σ0.S) → doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v) < ⊤ := fun v h =>
      quotientNorm_lt_top_of_compact_support (hF v h).1 (hF v h).2.1 (hF v h).2.2
    have hC : 0 ≤ Cst n := tsum_nonneg fun m => by positivity
    classical
    let B : V E → ℝ := fun v => if h : ∀ w ∈ v.1, w ∉ σ0.S then max 1 (Bo ⟨v, h⟩)
      else max 1 (doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v)).toReal
    refine ⟨B, fun v => by simp only [B]; split_ifs <;> exact le_max_left _ _, ?_, fun τ v => ?_⟩
    · refine Summable.of_norm_bounded_eventually (g := fun v : V E => Cst n * residueCardAbove v ^ (-(3 / 2) : ℝ))
        ((UnitaryLift.summable_placeAboveCard_rpow_neg (σ := 3 / 2) (by norm_num)).mul_left _) ?_
      filter_upwards [ev_off σ0.S, hOdd, hN1, hsph'] with v hoff hodd hv1 hs
      have h1 := hBo1 ⟨v, hoff⟩ hodd hv1 (hs hoff)
      have hq : 0 ≤ Cst n * residueCardAbove v ^ (-3 / 2 : ℝ) := mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (one_lt_placeResidueCard v).le) _)
      have e : (-(3 / 2) : ℝ) = -3 / 2 := by norm_num
      simp only [B, dif_pos hoff, e]
      rw [Real.norm_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
      have : max 1 (Bo ⟨v, hoff⟩) ≤ 1 + Cst n * residueCardAbove v ^ (-3 / 2 : ℝ) := max_le (by linarith) h1
      linarith
    · by_cases h : ∀ w ∈ v.1, w ∉ σ0.S
      · rw [fam_off h]; simp only [B, dif_pos h]
        exact (hBo2 ⟨v, h⟩ τ).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      · rw [fam_on h]; simp only [B, dif_neg h]
        calc doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v) = ENNReal.ofReal (doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v)).toReal :=
              (ENNReal.ofReal_toReal (hS v h).ne).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · obtain ⟨v, hv, m0, hlc, hcs, hrep, horth⟩ := hcusp
    exact ⟨v, m0, hlc, hcs, fun τ g => by rw [fam_on hv]; exact hrep g, horth⟩
end UnitaryConverseTheorem.LocalSectionFamily
end
end
