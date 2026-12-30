import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.KernelDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
open SimpleTraceFormula SimpleTraceFormula.CuspFormSmoothing
section abs
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL adelicUnipotent_rational₂ adelicUnipotent_add₂ uA continuous_adelicUnipotent₂ adelicUnipotent_mem_radical₂
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)}
theorem isContDiffKernel_of_eq_mul {k : ℕ} (emb : IsClosedEmbedding j) {α : H → ℂ} (ac : Continuous α) (as : HasCompactSupport α)
    {a : (ι → ι → R) → ℂ} (ha : ContDiff ℝ k a) {b : H → ℂ} {C : ℝ} (hb : ∀ g, ‖b g‖ ≤ C)
    (e : ∀ y ∈ (pF.comp j).ker, ∀ g, α (y * g) = a (matL (j (y * g))) * b g) :
    IsContDiffKernel k (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) α := by
  have ind : ∀ V ∈ 𝓝 (1 : H), ∃ V' ∈ 𝓝 (1 : GL ι (R × B)), j ⁻¹' V' ⊆ V := fun V hV => by
    rw [emb.isInducing.nhds_eq_comap, map_one] at hV; exact mem_comap.1 hV
  refine ⟨ac, as, fun V hV => ?_, fun g => matL (j g), fun g => FlathNumberField.lL (matL (j g) - matL (1 : GL ι (R × B))),
    Fintype.card ι, C, a, b, continuous_archimedeanMatrix₂.comp emb.continuous, by positivity, fun g x => by simp only [FlathNumberField.step_leftMul_archimedeanMatrix, map_mul],
    fun g => (FlathNumberField.norm_leftMul_le _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)), ha, hb, e⟩
  obtain ⟨V', hV', hVV⟩ := ind V hV
  obtain ⟨δ, d0, hδ⟩ := near_L hV'
  exact ⟨δ, d0, fun y hy hd => hVV (hδ _ hy (le_trans (by simp [dL]) hd))⟩
end abs
section GA
open AutomorphicRepresentationsGL (GA)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG adK ArchimedeanCompletionProduct pF pI dL)
open AutomorphicRepresentationsGL (CP)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def IsContDiffTestFunction (k : ℕ) (a : ArchimedeanGL₄ K n → ℂ) : Prop := HasCompactSupport a ∧
  ∃ Φ : (AutomorphicRepresentationsGL.RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ) → ℂ, ContDiff ℝ k Φ ∧
    ∀ g, a g = Φ (fun w i j => (g.1 w).val i j, fun w i j => (g.2 w).val i j)
theorem IsContDiffTestFunction.cont {k : ℕ} {a : ArchimedeanGL₄ K n → ℂ} (h : IsContDiffTestFunction k a) : Continuous a := by
  obtain ⟨-, Φ, hΦ, e⟩ := h
  have : a = Φ ∘ SimpleTraceFormula.Soft.ent := funext e
  rw [this]; exact hΦ.continuous.comp SimpleTraceFormula.Soft.ent_cont
theorem isContDiffKernel_tensor {k : ℕ} {A : ArchimedeanGL₄ K n → ℂ} {f : GF K n → ℂ} (hA : IsContDiffTestFunction k A) (hf : IsLocallyConstantCompactSupport₂ f) :
    IsContDiffKernel k (Fin n → Fin n → ArchimedeanCompletionProduct K) (pF.comp (jG (K := K) (ι := Fin n))).ker (fun g : GA K (Fin n) => dL (jG (K := K) (ι := Fin n) g))
      (fun x : GA K (Fin n) => A x.1 * f x.2) := by
  have Ac := hA.cont
  obtain ⟨As, Φ, hΦ, eΦ⟩ := hA
  obtain ⟨C, hC⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
  have hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun M : Fin n → Fin n → ArchimedeanCompletionProduct K =>
      ((fun w i j => (M i j).1 w, fun w i j => (M i j).2 w) :
        (AutomorphicRepresentationsGL.RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ))) := by fun_prop
  refine isContDiffKernel_of_eq_mul (j := jG (K := K) (ι := Fin n)) isClosedEmbedding_jG ((Ac.comp continuous_fst).mul (hf.1.continuous.comp continuous_snd)) ?_
    (hΦ.comp (contDiff_infty.1 hL k)) (b := fun g => f g.2) (C := C) (fun g => hC _) fun y hy g => ?_
  · refine HasCompactSupport.intro (As.isCompact.prod hf.2.isCompact) fun x hx => ?_
    by_cases h1 : x.1 ∈ tsupport A
    · have h2 : x.2 ∉ tsupport f := fun h2 => hx ⟨h1, h2⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  · have y2 : y.2 = 1 := hy
    simp only [Prod.snd_mul, y2, one_mul, Function.comp_apply]
    rw [eΦ]; rfl
theorem smoothing_bounded_of_finite_order (sf : AdelicGroupProperties) (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) [LG (GA K (Fin n))] [Countable (Gam K n c)]
    (μ : Measure (GA K (Fin n))) [IsTwoSidedHaarMeasure μ] (D : Set (GA K (Fin n))) (hD : IsFundamentalDomain (Gam K n c) D μ) (hn : 0 < n) (hc : 0 < c)
    {Ω : Set (GA K (Fin n))} (hΩ : IsCompact Ω) : ∃ k : ℕ, ∀ (a : ArchimedeanGL₄ K n → ℂ) (f : GF K n → ℂ), IsContDiffTestFunction k a → IsLocallyConstantCompactSupport₂ f →
      tsupport (fun x : GA K (Fin n) => a x.1 * f x.2) ⊆ Ω → ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D,
      ∃ C, ∀ g, ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ C := by
  have s := sf K n
  haveI := s.lgF
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have hmem : ∀ γ ∈ Gam K n c, ∃ (η : GL (Fin n) K) (m : ℤ), γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ m :=
    fun γ h => let ⟨p, hp, _⟩ := (s.mem hn c hc γ).1 h; ⟨p.1, p.2, hp⟩
  have g1 := CuspFormSmoothing.exists_siegel_decomposition_adelic hn χ P hc
  have g3 := fun c0 (_ : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) c0)) =>
    CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := Gam K n c) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc hn c hc) (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) c0
  have g2 : ∀ {Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n))}, IsCompact Ω → ∀ {ω Y : Set (GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K))},
      IsCompact ω → IsCompact Y → _ := fun {_} hΩ {_ _} hω hY => CuspFormSmoothing.countA hn χ hc hmem hΩ hω hY
  obtain ⟨k, hk⟩ := conv_decay_of_contDiffKernel (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) (j := LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) P μ hD
    (fun c0 hc0 => CuspFormSmoothing.nh_jG_of_exists_lt c0 hc0) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG g1 g2 (fun c0 _ => g3 c0 inferInstance) CuspFormSmoothing.mkA (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) hΩ
  refine ⟨k, fun a f ha hf hs φ hφ => ?_⟩
  obtain ⟨C, hC⟩ := hk _ (isContDiffKernel_tensor ha hf) hs (CuspFormSmoothing.awA (A := a) s.tdF hf) φ hφ
  exact ⟨C, fun g => hC g⟩
end GA
end UnitaryWhittaker.R.FiniteOrderFactorisation
