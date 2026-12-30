import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Smoothing
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.CuspFormDecay
open Red hiding aT
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
noncomputable def jj : G1 K (Fin n) →* GL (Fin n) (ArchimedeanCompletionProduct K × FiniteAdeles₄ K) := jG.comp (G1 K (Fin n)).subtype
theorem smoothed_cusp_bounded_normOne (μ : Measure (G1 K (Fin n))) [μ.IsHaarMeasure] {D} (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) {α : G1 K (Fin n) → ℂ}
    (ka : Ker (Fin n → Fin n → ArchimedeanCompletionProduct K) ((FlathNumberField.pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (ι := Fin n)).comp jj).ker
      (fun g => FlathNumberField.dL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj g)) α)
    (aw : ∀ᶠ w in 𝓝 (1 : GL (Fin n) (ArchimedeanCompletionProduct K × FiniteAdeles₄ K)), FlathNumberField.pI (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) w = 1 → ∀ y z : G1 K (Fin n), jj y = w → α (y⁻¹ * z) = α z) :
    ∀ φ ∈ C2 (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D, ∃ C, ∀ g, ‖cv μ α φ g‖ ≤ C := by
  obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin n)
  let P : KD (adK χ) (Fin n) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  have ld : ∀ g : GA K (Fin n), (adK χ).LogDet₂ (jG g) = 0 ↔ g ∈ G1 K (Fin n) := fun g => by
    rw [AD.LogDet₂, det_jG_eq_vI_detA, AutomorphicRepresentationsGL.mem_normOneSubgroup]
    show LogIdeleNorm _ = 0 ↔ _
    rw [LK_vI_eq_log_abI]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (ideleNorm_pos₂ _), fun h => by rw [h, Real.log_one]⟩
  have X : IsNormOneEmbedding (adK χ) (jj (K := K) (n := n)) (Γ1 K (Fin n)) :=
    ⟨isClosedEmbedding_jG.comp isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal, fun g => ⟨fun ⟨h, e⟩ => e ▸ (ld _).2 h.2,
      fun h => ⟨⟨tG g, (ld _).1 (by rwa [jG_tG_eq_self])⟩, jG_tG_eq_self g⟩⟩, fun h => mem_Γ1.trans (exists_congr fun γ =>
      isClosedEmbedding_jG.injective.eq_iff.symm)⟩
  exact SimpleTraceFormula.CuspFormSmoothing.gen P μ hD (𝒩 := 𝒩 K (Fin n)) (fun c hc => ⟨c, hc, Subgroup.ext fun u => by
      rw [Subgroup.mem_comap, SymplecticTransfer.mem_unipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
      refine ⟨fun h => ⟨fun w => h.map (eR w), fun w => h.map (eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
      refine adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_) ((h.2.2 a b hab).trans ?_) <;>
        simp only [Matrix.one_apply] <;> split_ifs <;> rfl⟩) X.emb (X.sieg P) (@fun Ω hΩ ω Y hω hY => X.count hΩ hω hY)
    (fun c _ => X.isQ) (fun c u h => ⟨(X.mkN u h).1, X.embedding_mk_radical u h⟩)
    (fun η => ⟨X.mk1 _ ((adK χ).Ld_rat_eq_zero η), (X.gam _).2 ⟨η, (X.j_mk _ _).symm⟩, X.j_mk _ _⟩) ka aw
end RankinSelbergTheory.S1
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isClosedEmbedding_jj : IsClosedEmbedding (jj (K := K) (n := n)) := isClosedEmbedding_jG.comp isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal
theorem ker_of {a : (Fin n → Fin n → ArchimedeanCompletionProduct K) → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) {b : G1 K (Fin n) → ℂ} {C : ℝ}
    (hb : ∀ g, ‖b g‖ ≤ C) (hbR : ∀ y, FlathNumberField.pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj y) = 1 → ∀ g, b (y * g) = b g) {β : G1 K (Fin n) → ℂ}
    (hc : Continuous β) (hs : HasCompactSupport β) (he : ∀ g, β g = a (FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj g)) * b g) :
    CuspFormDecay.Ker (Fin n → Fin n → ArchimedeanCompletionProduct K) ((FlathNumberField.pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (ι := Fin n)).comp jj).ker
      (fun g => FlathNumberField.dL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj g)) β := by
  refine ⟨hc, hs, fun V hV => ?_, fun g => FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj g),
    fun g => lL (FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jj g) - FlathNumberField.matL (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (1 : GL (Fin n) (ArchimedeanCompletionProduct K × FiniteAdeles₄ K))), Fintype.card (Fin n), C, a, b,
    continuous_archimedeanMatrix₂.comp isClosedEmbedding_jj.continuous, by positivity, fun g x => by simp only [step_leftMul_archimedeanMatrix, map_mul],
    fun g => (norm_leftMul_le _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)), ha, hb,
    fun y hy g => by rw [he, hbR y hy g]⟩
  have : ∃ V' ∈ 𝓝 (1 : GL (Fin n) (ArchimedeanCompletionProduct K × FiniteAdeles₄ K)), jj ⁻¹' V' ⊆ V := by
    rw [isClosedEmbedding_jj.isInducing.nhds_eq_comap, map_one] at hV; exact mem_comap.1 hV
  obtain ⟨V', a1, b1⟩ := this
  obtain ⟨δ, d0, hδ⟩ := near_L a1
  exact ⟨δ, d0, fun y hy hd => b1 (hδ _ hy (le_trans (by simp [FlathNumberField.dL]) hd))⟩
end RankinSelbergTheory.S1
end
end
