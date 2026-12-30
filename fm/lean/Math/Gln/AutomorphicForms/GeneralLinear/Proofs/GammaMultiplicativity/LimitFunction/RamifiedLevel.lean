import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.VanishingCaseRamified

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LimitFunctionRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.L_k37 GeneralLinearForms.Proofs₂.GammaLimitFunction
open GeneralLinearForms.Proofs₂.VanishingCaseRamified (localCharacter_inv_ne_zero cx_eq_one_of_near_one cx_inv_varpi_eq_one exists_level_localTwist localTwist_mid det_singleEntryDiagonal unitMean_twl_eq_akX_mul_cx)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

def UntwistedByDeterminant (ξ : CharactersOfLevelTrivialAt v ϖ t) (Ft' : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : ℂ := Ft' g * (cx v ξ.1⁻¹ (GeneralLinearGroup.det g))⁻¹

theorem cx_det_ai_mul (hm : St_mat) (η : CharactersOfLevelTrivialAt v ϖ t) {i : ℕ} (hi : i < n) (τ : (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) :
    cx v η.1⁻¹ (GeneralLinearGroup.det (ai n i τ * g)) = cx v η.1⁻¹ τ * cx v η.1⁻¹ (GeneralLinearGroup.det g) := by
  rw [map_mul, det_singleEntryDiagonal hm hi, map_mul]

theorem tp (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ξ : CharactersOfLevelTrivialAt v ϖ t) {i : ℕ} (hi : i < n)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hMid : Mid (auxiliaryLocalDatum₂ v ξ F)) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {Ft' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hL : IsEventualValue P ρ (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F)) Ft') {ι : Type} (s : Finset ι) (c : ι → ℂ) (gs : ι → GL (Fin n) (v.adicCompletion k))
    (h : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ∑ x ∈ s, c x * F (ai n i (ϖ ^ j * u) * gs x) = 0) :
    ∑ x ∈ s, c x * UntwistedByDeterminant ξ Ft' (gs x) = 0 := by
  obtain ⟨j₀, h0⟩ := h
  have := tr hρ hL s (fun x => c x * (cx v ξ.1⁻¹ (GeneralLinearGroup.det (gs x)))⁻¹) gs ⟨j₀, fun j hj => sum_mul_unitMean_eq_zero hlc hc hm μ hMid ϖ i _ _ _ j fun u hu => by
    have e : ∀ x, c x * (cx v ξ.1⁻¹ (GeneralLinearGroup.det (gs x)))⁻¹ * auxiliaryLocalDatum₂ v ξ F (ai n i (ϖ ^ j * u) * gs x) = cx v ξ.1⁻¹ (ϖ ^ j * u) * (c x * F (ai n i (ϖ ^ j * u) * gs x)) := fun x => by
      unfold auxiliaryLocalDatum₂
      rw [cx_det_ai_mul hm ξ hi]
      have := localCharacter_inv_ne_zero ξ (GeneralLinearGroup.det (gs x))
      field_simp
    simp only [e]
    rw [← Finset.mul_sum, h0 j hj u hu, mul_zero]⟩
  rw [← this]
  exact Finset.sum_congr rfl fun x _ => by unfold UntwistedByDeterminant; ring

theorem tp2 (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ξ : CharactersOfLevelTrivialAt v ϖ t) {i : ℕ} (hi : i < n)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hMid : Mid (auxiliaryLocalDatum₂ v ξ F)) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {Ft' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hL : IsEventualValue P ρ (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F)) Ft') (g g' : GL (Fin n) (v.adicCompletion k)) (z : ℂ)
    (h : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → F (ai n i (ϖ ^ j * u) * g') = z * F (ai n i (ϖ ^ j * u) * g)) :
    UntwistedByDeterminant ξ Ft' g' = z * UntwistedByDeterminant ξ Ft' g := by
  obtain ⟨j₀, h0⟩ := h
  have := tp hlc hc hm μ ξ hi hMid hρ hL (Finset.univ : Finset (Fin 2)) ![1, -z] ![g', g] ⟨j₀, fun j hj u hu => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h0 j hj u hu]; simp⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  simp at this
  linear_combination this

theorem pB (hb : St_bas) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (hϖ : Unif v ϖ) (i : ℕ)
    {ρ₀ : ℝ} (hch : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ₀) (hty : ∀ y g, Uni y → F (y * g) = psi (ev v (SymmetricFunctions.sup i y)) * F g)
    (y g : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 →
      F (ai n i (ϖ ^ j * u) * (y * g)) = psi (ev v (SymmetricFunctions.sup (i + 1) y)) * F (ai n i (ϖ ^ j * u) * g) := by
  obtain ⟨j₀, h0⟩ := small hb hϖ (ee i y) hch.pos
  refine ⟨j₀, fun j hj u hu => ?_⟩
  have e : ai n i (ϖ ^ j * u) * (y * g) = (ai n i (ϖ ^ j * u) * y * (ai n i (ϖ ^ j * u))⁻¹) * (ai n i (ϖ ^ j * u) * g) := by group
  rw [e, hty (ai n i (ϖ ^ j * u) * y * (ai n i (ϖ ^ j * u))⁻¹) _ (uni_conj _ y hy), sup_conj, hch.add, hch.one _ (h0 j hj u hu), one_mul]

theorem pRel (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ξ : CharactersOfLevelTrivialAt v ϖ t) {i : ℕ} (hi : i < n)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hMid : Mid (auxiliaryLocalDatum₂ v ξ F)) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {Ft' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hL : IsEventualValue P ρ (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F)) Ft') (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (h : WhittakerRays.act m F = 0) : WhittakerRays.act m (UntwistedByDeterminant ξ Ft') = 0 := by
  funext g
  refine tp hlc hc hm μ ξ hi hMid hρ hL m.support (fun x => m x) (fun x => g * x) ⟨0, fun j _ u _ => ?_⟩
  have := congrFun h (ai n i (ϖ ^ j * u) * g)
  simpa [WhittakerRays.act, Finsupp.sum, mul_assoc] using this

theorem pLev (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ξ : CharactersOfLevelTrivialAt v ϖ t) {i : ℕ} (hi : i < n)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hMid : Mid (auxiliaryLocalDatum₂ v ξ F)) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {Ft' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hL : IsEventualValue P ρ (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F)) Ft') {t' : v.adicCompletion k} (h : HasLevelAlong v (MonoidHom.id _) t' F) : HasLevelAlong v (MonoidHom.id _) t' (UntwistedByDeterminant ξ Ft') := by
  intro κ hκ g
  rw [tp2 hlc hc hm μ ξ hi hMid hρ hL g _ 1 ⟨0, fun j _ u _ => ?_⟩, one_mul]
  rw [one_mul, ← mul_assoc]
  exact h κ hκ _

end GeneralLinearForms.Proofs₂.LimitFunctionRamified
