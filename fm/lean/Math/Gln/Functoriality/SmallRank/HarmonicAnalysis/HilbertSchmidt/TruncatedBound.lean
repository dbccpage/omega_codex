import Gln.Functoriality.SmallRank.HarmonicAnalysis.HilbertSchmidt.ConvolutionBlocks
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.EmptyLevel
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.IwasawaIntegration
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Duality
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Compactness
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel TwistedTraceFormula.ProductIntegratedOperator TwistedTraceFormula.HilbertSchmidtConvolution TwistedTraceFormula.C TwistedTraceFormula.C.EmptyLevelBound
namespace HilbertSchmidtConvolution
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
theorem measurable_Nc {U : Set H} (hU : MeasurableSet U) : Measurable (ConjugateCount Γ U) := by
  have e : ConjugateCount Γ U = fun x => (∑' γ : Γ, U.indicator (fun _ => (1 : ENNReal)) (x⁻¹ * γ * x)).toReal := by
    funext x
    rw [ENNReal.tsum_toReal_eq fun γ => by by_cases h : x⁻¹ * γ * x ∈ U <;> simp [h]]
    refine tsum_congr fun γ => ?_
    by_cases h : x⁻¹ * γ * x ∈ U <;> simp [h]
  rw [e]
  refine (Measurable.tsum fun γ => ?_).ennreal_toReal
  exact (measurable_const.indicator hU).comp (show Continuous fun x : H => x⁻¹ * γ * x by fun_prop).measurable
theorem Nc_mul_left_invariant (U : Set H) {γ₀ : H} (h : γ₀ ∈ Γ) (x : H) : ConjugateCount Γ U (γ₀ * x) = ConjugateCount Γ U x := by
  let a : Γ := ⟨γ₀, h⟩
  rw [ConjugateCount, ConjugateCount, ← (MulAut.conj a).toEquiv.tsum_eq]
  refine tsum_congr fun γ => ?_
  congr 1
  show (γ₀ * x)⁻¹ * (γ₀ * γ * γ₀⁻¹) * (γ₀ * x) = x⁻¹ * γ * x
  group
theorem exists_Nc_le_of_isCompact (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {U Ω : Set H} (hU : IsCompact U) (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, (∃ γ ∈ Γ, γ * x ∈ Ω) → ConjugateCount Γ U x ≤ c := by
  have hQ : IsCompact (Ω * U * Ω⁻¹) := (hΩ.mul hU).mul hΩ.inv
  refine ⟨((Ω * U * Ω⁻¹) ∩ Γ).ncard, Nat.cast_nonneg _, ?_⟩
  rintro x ⟨γ, hγ, hx⟩
  rw [← Nc_mul_left_invariant U hγ x, Nc_eq_ncard (fin_conj hΓ hU _)]
  set y := γ * x
  have m : ∀ δ ∈ {δ : Γ | y⁻¹ * δ.1 * y ∈ U}, δ.1 ∈ (Ω * U * Ω⁻¹) ∩ Γ := fun δ h =>
    ⟨⟨y * (y⁻¹ * δ.1 * y), ⟨y, hx, _, h, rfl⟩, y⁻¹, Set.inv_mem_inv.2 hx, by group⟩, δ.2⟩
  exact_mod_cast Set.ncard_le_ncard_of_injOn _ m Subtype.val_injective.injOn (hΓ _ hQ)
end gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n)
include d in
theorem exists_weighted_fundamentalDomain : True ∧ ∃ α, FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α := by
  have := d.hS.lgA
  exact ⟨trivial, (fdx deg1 E (n + 1) ∅ ∅ (by omega)).2.2.1⟩
theorem I_eq {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ} (hα : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀)
    {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ} (Fm : Measurable F) (F0 : ∀ x, 0 ≤ F x) (F1 : ∀ x, F x ≤ 1)
    (Fi : ∀ γ ∈ Gam E (n + 1) (Real.log 2), ∀ x, F (γ * x) = F x) {Ω : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1)))} (hΩ : IsCompact Ω)
    (Fs : ∀ x, F x ≠ 0 → ∃ γ ∈ Gam E (n + 1) (Real.log 2), γ * x ∈ Ω) {U : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1)))} (hU : IsCompact U) :
    Integrable (fun x => F x * ConjugateCount (Gam E (n + 1) (Real.log 2)) U x) (d.μ.restrict d.D) ∧
    ∫ x in d.D, F x * ConjugateCount (Gam E (n + 1) (Real.log 2)) U x ∂d.μ =
      ∫ x : AdelicLeviType E (n + 1) ∅, α₀ x * F (x : AdelicGeneralLinear E (n + 1)) * (∑' γ : RationalLeviTwoPowerGroup E (N := n + 1) ∅,
        U.indicator (fun _ => (1 : ℝ)) ((x : AdelicGeneralLinear E (n + 1))⁻¹ * γ * x)) ∂μ0 d := by
  have := d.hS.lgA
  have := d.haar
  have := d.cnt
  have hdisc := d.hS.disc (Nat.succ_pos n) (Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  have hvol : d.μ d.D < ⊤ := (d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD _)
  set Γ := Gam E (n + 1) (Real.log 2) with hΓd
  have hNm : Measurable (ConjugateCount Γ U) := measurable_Nc hU.measurableSet
  have hm : Measurable fun x => F x * ConjugateCount Γ U x := Fm.mul hNm
  obtain ⟨c, c0, hc⟩ := exists_Nc_le_of_isCompact hdisc hU hΩ
  have hb : ∀ x, ‖F x * ConjugateCount Γ U x‖ ≤ c := fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (F0 x) (conjCount_Nc_nonneg _ _ _))]
    by_cases h0 : F x = 0
    · simpa [h0] using c0
    · calc F x * ConjugateCount Γ U x ≤ 1 * c := mul_le_mul (F1 x) (hc x (Fs x h0)) (conjCount_Nc_nonneg _ _ _) zero_le_one
        _ = c := one_mul c
  have hw := wt_eq (μ := d.μ) (d.hD _) hvol (α := fun x => α₀ (eM x))
    (hα.1.comp (eM (E := E) (N := n + 1)).continuous.measurable) (fun m => hα.2.1 _) (fun x => wt_sum hα x)
    (Φ := fun x => ((F x * ConjugateCount Γ U x : ℝ) : ℂ)) (Complex.measurable_ofReal.comp hm).aestronglyMeasurable (C := c)
    (fun x => by rw [Complex.norm_real]; exact hb x)
    (fun γ hγ m => by rw [Fi γ hγ, Nc_mul_left_invariant U hγ])
  refine ⟨Measure.integrableOn_of_bounded hvol.ne hm.aestronglyMeasurable (.of_forall hb), ?_⟩
  apply Complex.ofReal_injective
  have e1 : ((∫ x in d.D, F x * ConjugateCount Γ U x ∂d.μ : ℝ) : ℂ) = ∫ x in d.D, ((F x * ConjugateCount Γ U x : ℝ) : ℂ) ∂d.μ := integral_ofReal.symm
  have e3 : ((∫ x : AdelicLeviType E (n + 1) ∅, α₀ x * F (x : AdelicGeneralLinear E (n + 1)) * (∑' γ : RationalLeviTwoPowerGroup E (N := n + 1) ∅,
        U.indicator (fun _ => (1 : ℝ)) ((x : AdelicGeneralLinear E (n + 1))⁻¹ * γ * x)) ∂μ0 d : ℝ) : ℂ) =
      ∫ x : AdelicLeviType E (n + 1) ∅, ((α₀ x * F (x : AdelicGeneralLinear E (n + 1)) * (∑' γ : RationalLeviTwoPowerGroup E (N := n + 1) ∅,
        U.indicator (fun _ => (1 : ℝ)) ((x : AdelicGeneralLinear E (n + 1))⁻¹ * γ * x)) : ℝ) : ℂ) ∂μ0 d := integral_ofReal.symm
  rw [e1, hw.2, e3, μ0]
  refine Eq.trans ?_ ((eM (E := E) (N := n + 1)).toHomeomorph.measurableEmbedding.integral_map _).symm
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e2 : ConjugateCount Γ U x = ∑' γ : RationalLeviTwoPowerGroup E (N := n + 1) ∅, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ * x) := by
    rw [hΓd, ← leviLattice_eq]; rfl
  show ((α₀ (eM x) : ℝ) : ℂ) * ((F x * ConjugateCount Γ U x : ℝ) : ℂ) = ((α₀ (eM x) * F x *
    ∑' γ : RationalLeviTwoPowerGroup E (N := n + 1) ∅, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ * x) : ℝ) : ℂ)
  rw [e2]
  push_cast
  ring
end HilbertSchmidtConvolution
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel TwistedTraceFormula.ProductIntegratedOperator TwistedTraceFormula.HilbertSchmidtConvolution TwistedTraceFormula.C TwistedTraceFormula.C.EmptyLevelBound
attribute [local instance] complexPlaceLinearOrder
set_option maxHeartbeats 3200000 in
theorem hSconv (hC : C.PolynomialLatticeCount) (hF : C.TruncationInvariantCompactSupport) : TruncatedConvHilbertSchmidtBound := by
  intro E _ _ n d μ hμ δ _ _ w B φ h2 χ hk hφ hχ
  have := d.hS.lgA
  have := d.haar
  have := d.cnt
  have hdisc := d.hS.disc (Nat.succ_pos n) (Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  obtain ⟨f, cf, sf, hf⟩ := blocks d μ hμ w B φ hk hφ
  let tw : (d.g.H → ℂ) → Set d.g.H := fun a => tsupport a * (tsupport a)⁻¹
  let U : Set d.g.H := (⋃ z : IxC E n δ × IxC E n δ, tw (f z.1 z.2)) ∪ ⋃ z : IxC E n δ × IxC E n δ, tw (adj (f z.1 z.2))
  have hU : IsCompact U := (isCompact_iUnion fun z => (sf _ _).isCompact.mul (sf _ _).isCompact.inv).union
    (isCompact_iUnion fun z => (adj_supp (sf _ _)).isCompact.mul (adj_supp (sf _ _)).isCompact.inv)
  have u1 : ∀ p q, tw (f p q) ⊆ U := fun p q => Set.subset_union_of_subset_left
    (Set.subset_iUnion (fun z : IxC E n δ × IxC E n δ => tw (f z.1 z.2)) (p, q)) _
  have u2 : ∀ p q, tw (adj (f p q)) ⊆ U := fun p q => Set.subset_union_of_subset_right
    (Set.subset_iUnion (fun z : IxC E n δ × IxC E n δ => tw (adj (f z.1 z.2))) (p, q)) _
  obtain ⟨α, hα⟩ := (HilbertSchmidtConvolution.exists_weighted_fundamentalDomain d).2
  obtain ⟨C, k, hCk⟩ := hC deg1 h2 dual (cpt deg1) E (n + 1) (μ0 d) α χ U (μ0_haar d) hα hχ hU
  set K₁ : ℝ := ∑ p, ∑ q, (eLpNorm (f p q) 2 d.g.μ).toReal ^ 2 with hK₁
  set K₂ : ℝ := ∑ p, ∑ q, (eLpNorm (adj (f q p)) 2 d.g.μ).toReal ^ 2 with hK₂
  have K₁0 : 0 ≤ K₁ := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by positivity
  have K₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by positivity
  refine ⟨(K₁ + K₂) * C, k, fun T hT Mh A hM hA => ?_⟩
  obtain ⟨Fi, Fm, Fb, Ω, hΩ, Fs⟩ := hF E n h2 χ hχ T (by linarith)
  obtain ⟨hI, hE⟩ := I_eq d hα Fm (fun x => (Fb x).1) (fun x => (Fb x).2) Fi hΩ Fs hU
  have hIb : ∫ x in d.D, FT h2 χ T x * ConjugateCount (Gam E (n + 1) (Real.log 2)) U x ∂d.μ ≤ C * (1 + T) ^ k := by
    rw [hE]; exact hCk T hT
  have hI0 : 0 ≤ ∫ x in d.D, FT h2 χ T x * ConjugateCount (Gam E (n + 1) (Real.log 2)) U x ∂d.μ :=
    integral_nonneg fun x => mul_nonneg (Fb x).1 (conjCount_Nc_nonneg _ _ _)
  have hT' := hf A hA
  have b1 : ∀ K : ℝ, K ≤ K₁ + K₂ → 0 ≤ K → K * ∫ x in d.D, FT h2 χ T x * ConjugateCount (Gam E (n + 1) (Real.log 2)) U x ∂d.μ ≤
      (K₁ + K₂) * C * (1 + T) ^ k := fun K h1 h0 => by
    calc _ ≤ (K₁ + K₂) * ∫ x in d.D, FT h2 χ T x * ConjugateCount (Gam E (n + 1) (Real.log 2)) U x ∂d.μ :=
          mul_le_mul_of_nonneg_right h1 hI0
      _ ≤ (K₁ + K₂) * (C * (1 + T) ^ k) := mul_le_mul_of_nonneg_left hIb (by positivity)
      _ = _ := by ring
  exact ⟨hs_mono (hs_left (hD := d.g.hD) hdisc cf sf hU (fun p q => u1 p q) (fun x => (Fb x).1) Fm hI hM A hT') (b1 _ (by linarith) K₁0),
    hs_mono (hs_right (hD := d.g.hD) hdisc cf sf hU (fun p q => u2 p q) (fun x => (Fb x).1) Fm hI hM A hT') (b1 _ (by linarith) K₂0)⟩
end TwistedTraceFormula
end
end
