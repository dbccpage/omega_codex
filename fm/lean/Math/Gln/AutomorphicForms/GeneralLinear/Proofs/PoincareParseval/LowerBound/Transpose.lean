import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_low0
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut

section loc
variable {L H : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L] [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ν : Measure L) [ν.IsHaarMeasure] {j : L →* H} {α : L → ℂ} {w : H → ℂ}

theorem continuous_convolution_along_hom [FirstCountableTopology H] [LocallyCompactSpace H] (hj : Continuous j) (hα : IsContinuousCompactSupport₅ α) (hw : Continuous w) : Continuous (AdaptedFunctions.cj ν j α w) := by
  have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun (g : H) (x : L) => α x * w (g * j x))
    ((hα.1.comp continuous_snd).mul (hw.comp (continuous_fst.mul (hj.comp continuous_snd)))) hα.2.isCompact
  refine this.congr fun g => ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

theorem integrable_mul_rightTranslate_along_hom (hj : Continuous j) (hα : IsContinuousCompactSupport₅ α) (hw : Continuous w) (g : H) : Integrable (fun x => α x * w (g * j x)) ν :=
  (hα.1.mul (hw.comp (continuous_const.mul hj))).integrable_of_hasCompactSupport hα.2.mul_right

theorem cc_inv (hα : IsContinuousCompactSupport₅ α) : IsContinuousCompactSupport₅ fun x => α x⁻¹ := ⟨hα.1.comp continuous_inv, hα.2.comp_homeomorph (Homeomorph.inv L)⟩

theorem fubini_integral_swap_compact_support [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [SFinite μ] (hα : IsContinuousCompactSupport₅ α) {K : H → L → ℂ} (hK : Continuous K.uncurry) {C : ℝ} (hC : ∀ h x, ‖K h x‖ ≤ C)
    {s : Set H} (hs : μ s < ⊤) (h0 : ∀ h, ∀ x ∈ tsupport α, K h x ≠ 0 → h ∈ s) : ∫ h, ∫ x, α x * K h x ∂ν ∂μ = ∫ x, α x * ∫ h, K h x ∂μ ∂ν := by
  rw [integral_integral_swap]
  · simp only [integral_const_mul]
  obtain ⟨A, hA⟩ := hα.1.bounded_above_of_compact_support hα.2
  rw [← integrableOn_iff_integrable_of_support_subset (s := s ×ˢ tsupport α) (fun p hp =>
    ⟨h0 p.1 p.2 (subset_tsupport _ fun e => hp (by simp [Function.uncurry, e])) fun e => hp (by simp [Function.uncurry, e]), subset_tsupport _ fun e => hp (by simp [Function.uncurry, e])⟩)]
  refine Measure.integrableOn_of_bounded (M := A * C) ?_ ((hα.1.comp continuous_snd).mul hK).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hs.ne hα.2.isCompact.measure_lt_top.ne
  · simp only [Function.uncurry, norm_mul]
    exact mul_le_mul (hA _) (hC _ _) (norm_nonneg _) ((norm_nonneg _).trans (hA 1))
end loc

theorem exists_isCompact_unipotentSaturation_of_mul_mem {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} {L : Type} [Group L] [TopologicalSpace L] {j : L →* GL (Fin n) R} (hj : Continuous j)
    {K : Set L} (hK : IsCompact K) {Ω : Set (GL (Fin n) R)} (hΩ : IsCompact Ω) : ∃ Ω', IsCompact Ω' ∧ ∀ g, ∀ x ∈ K, g * j x ∈ UnipotentSaturation₂ Ω → g ∈ UnipotentSaturation₂ Ω' := by
  refine ⟨_, (hΩ.prod hK).image (f := fun p => p.1 * (j p.2)⁻¹) (by fun_prop), ?_⟩
  rintro g x hx ⟨y, hy, h⟩
  exact ⟨y, hy, (_, x), ⟨h, hx⟩, by simp only; group⟩

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem right_int (B : St_base) {F : G k m → ℂ} (hF : Continuous F) (hi : IsInvariantRationalUnipotentFromRow 0 F) (y : G k m) : ∫ g, F (g * y) ∂qm k m 0 = ∫ g, F g ∂qm k m 0 := by
  have := (B.trans _ _ (qm k m 0) (qm k m 0) (fun g => F (g * y)) F 1 one_pos (hF.comp (continuous_mul_const y)).measurable hF.measurable fun f hf _ => by
    rw [ENNReal.ofReal_one, one_mul]
    exact (B.right k m 0 (fun g => f (F g)) (hf.comp hF.measurable) (fun γ g hγ => by simp only [hi γ g hγ])).1 y).2
  rwa [ofReal_one, one_mul] at this

theorem adj (B : St_base) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L] [T2Space L] [LocallyCompactSpace L]
    [SecondCountableTopology L] (ν : Measure L) [ν.IsHaarMeasure] [ν.IsInvInvariant] {j : L →* G k m} (hj : Continuous j) {β : L → ℂ} (hβ : IsContinuousCompactSupport₅ β) {A φ : G k m → ℂ}
    (hA : Continuous A) (ne : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A) (cn : HasCompactSupportModUnipotent A) (hφ : Continuous φ) (bφ : ∃ C, ∀ g, ‖φ g‖ ≤ C) (iφ : IsInvariantRationalUnipotentFromRow 0 φ) :
    ∫ h, AdaptedFunctions.cj ν j β A h * φ h ∂qm k m 0 = ∫ h, A h * AdaptedFunctions.cj ν j (fun x => β x⁻¹) φ h ∂qm k m 0 := by
  have := (B.qm k m 0).2.1
  obtain ⟨C, hC⟩ := bd_of B hA ne cn
  obtain ⟨C', hC'⟩ := bφ
  obtain ⟨Ω, hΩ, hs⟩ := cn
  obtain ⟨Ω', hΩ', hs'⟩ := exists_isCompact_unipotentSaturation_of_mul_mem hj hβ.2.isCompact hΩ
  have b : ∀ g h, ‖A g * φ h‖ ≤ C * C' := fun g h => by
    rw [norm_mul]; exact mul_le_mul (hC _) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC 1))
  have e1 := fubini_integral_swap_compact_support ν (qm k m 0) hβ (K := fun h x => A (h * j x) * φ h) ((hA.comp (continuous_fst.mul (hj.comp continuous_snd))).mul (hφ.comp continuous_fst)) (fun _ _ => b _ _)
    (hn k m Ω' hΩ').1 fun h x hx h0 => hs' h x hx (hs _ (left_ne_zero_of_mul h0))
  have e2 := fubini_integral_swap_compact_support ν (qm k m 0) (cc_inv hβ) (K := fun h x => A h * φ (h * j x)) ((hA.comp continuous_fst).mul (hφ.comp (continuous_fst.mul (hj.comp continuous_snd)))) (fun _ _ => b _ _)
    (hn k m Ω hΩ).1 fun h x hx h0 => hs _ (left_ne_zero_of_mul h0)
  have g1 : ∀ h, AdaptedFunctions.cj ν j β A h * φ h = ∫ x, β x * (A (h * j x) * φ h) ∂ν := fun h => by simp only [AdaptedFunctions.cj, ← integral_mul_const, mul_assoc]
  have g2 : ∀ h, A h * AdaptedFunctions.cj ν j (fun x => β x⁻¹) φ h = ∫ x, β x⁻¹ * (A h * φ (h * j x)) ∂ν := fun h => by
    simp only [AdaptedFunctions.cj, ← integral_const_mul, mul_left_comm (A h)]
  simp only [g1, g2]
  rw [e1, e2, ← integral_inv_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 1
  rw [← right_int B (F := fun h => A (h * j x⁻¹) * φ h) ((hA.comp (continuous_mul_const _)).mul hφ) (fun γ g hγ => by simp only [mul_assoc, ne_invQ B ne γ _ hγ, iφ γ g hγ]) (j x)]
  simp only [map_inv, mul_inv_cancel_right]

end GeneralLinearForms.Proofs₂.PoincareParseval_low0
