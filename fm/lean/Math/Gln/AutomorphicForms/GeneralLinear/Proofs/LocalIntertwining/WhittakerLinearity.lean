import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalWhittakerLinearity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem inducedLevel_mono {L : List ℂ} {t t' : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : ‖t'‖ ≤ ‖t‖) (hF : IsInducedOfLevel v L t F) : IsInducedOfLevel v L t' F :=
  ⟨hF.1, fun κ hκ g => hF.2 κ ⟨hκ.1, fun a b => (hκ.2 a b).trans h⟩ g⟩

theorem exists_inducedLevel_translate (hk : LocalZetaFunction.CongruenceSubgroupConjugate) {L : List ℂ} {t : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F) (x : GL (Fin n) (v.adicCompletion k)) :
    ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ IsInducedOfLevel v L t' fun g : GL (Fin n) (v.adicCompletion k) => F (g * x) := by
  obtain ⟨t', h0, hle, hc⟩ := hk k v n t x⁻¹ ht
  refine ⟨t', h0, hle, fun y τ g hy => ?_, fun κ hκ g => ?_⟩
  · show F (y * dg τ * g * x) = _ * F (g * x)
    rw [mul_assoc]; exact hF.1 y τ (g * x) hy
  · show F (g * κ * x) = F (g * x)
    have := hF.2 _ (hc κ hκ) (g * x)
    rw [← this]; congr 1
    simp [mul_assoc]

theorem inducedLevel_smul_add {L : List ℂ} {t : v.adicCompletion k} {F F' : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : IsInducedOfLevel v L t F) (hF' : IsInducedOfLevel v L t F') (z : ℂ) : IsInducedOfLevel v L t (z • F + F') := by
  refine ⟨fun y τ g hy => ?_, fun κ hκ g => ?_⟩
  · show z * F _ + F' _ = _ * (z * F g + F' g)
    rw [hF.1 y τ g hy, hF'.1 y τ g hy]; ring
  · show z * F _ + F' _ = z * F g + F' g
    rw [hF.2 κ hκ g, hF'.2 κ hκ g]

theorem exists_whittaker_value_of_inducedLevel (hE : LocalZetaFunction.WhittakerFunctionalExists) {c : k} (hc : c ≠ 0) {L : List ℂ} {t : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F) : ∃ ℓ, IsLam v c F ℓ := by
  obtain ⟨r₀, h⟩ := hE k v n c t hc ht
  obtain ⟨ℓ, h1, _⟩ := h _ F hF.1 hF.2
  exact ⟨ℓ, r₀, h1⟩

theorem spec (hk : LocalZetaFunction.CongruenceSubgroupConjugate) (hE : LocalZetaFunction.WhittakerFunctionalExists) {c : k} (hc : c ≠ 0) {L : List ℂ} {t : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F) (g : GL (Fin n) (v.adicCompletion k)) :
    IsLam v c (fun x => F (x * g)) (PrincipalSeriesWhittakerFunction v c F g) := by
  obtain ⟨t', h0, _, hI⟩ := exists_inducedLevel_translate hk ht hF g
  exact Classical.epsilon_spec (exists_whittaker_value_of_inducedLevel hE hc h0 hI)

theorem cont (hl : LocalZetaFunction.LocallyConstantOfHasLevel) {L : List ℂ} {t : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F) : Continuous F :=
  (hl k v n t F ht hF.2).continuous

theorem continuous_translate_of_inducedLevel (hl : LocalZetaFunction.LocallyConstantOfHasLevel) {L : List ℂ} {t : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F) (g : GL (Fin n) (v.adicCompletion k)) : Continuous fun x => F (x * g) :=
  (cont hl ht hF).comp (continuous_mul_const g)

theorem whittakerFunction_smul_add₂ (hk : LocalZetaFunction.CongruenceSubgroupConjugate) (hl : LocalZetaFunction.LocallyConstantOfHasLevel) (hE : LocalZetaFunction.WhittakerFunctionalExists) (hL : LocalZetaFunction.WhittakerFunctionalUniqueLinear) {c : k} (hc : c ≠ 0) {L : List ℂ} {t : v.adicCompletion k} {F F' : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F) (hF' : IsInducedOfLevel v L t F') (z : ℂ) :
    PrincipalSeriesWhittakerFunction v c (z • F + F') = z • PrincipalSeriesWhittakerFunction v c F + PrincipalSeriesWhittakerFunction v c F' := by
  funext g
  have h1 := spec hk hE hc ht hF g
  have h2 := spec hk hE hc ht hF' g
  have h3 := spec hk hE hc ht (inducedLevel_smul_add hF hF' z) g
  have hs := ((hL k v n c _ _ _ (PrincipalSeriesWhittakerFunction v c F' g) z (continuous_translate_of_inducedLevel hl ht hF g) (continuous_translate_of_inducedLevel hl ht hF' g) h1).2.1 h2)
  exact ((hL k v n c _ _ _ _ 0 (continuous_translate_of_inducedLevel hl ht (inducedLevel_smul_add hF hF' z) g) (continuous_translate_of_inducedLevel hl ht hF g) h3).1 hs)

theorem inducedLevel_and_whittakerFunction_smul (hk : LocalZetaFunction.CongruenceSubgroupConjugate) (hl : LocalZetaFunction.LocallyConstantOfHasLevel) (hE : LocalZetaFunction.WhittakerFunctionalExists) (hL : LocalZetaFunction.WhittakerFunctionalUniqueLinear) {c : k} (hc : c ≠ 0) {L : List ℂ} {t : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F) (z : ℂ) :
    IsInducedOfLevel v L t (z • F) ∧ PrincipalSeriesWhittakerFunction v c (z • F) = z • PrincipalSeriesWhittakerFunction v c F := by
  have e : z • F = (z - 1) • F + F := by rw [sub_smul, one_smul, sub_add_cancel]
  refine ⟨e ▸ inducedLevel_smul_add hF hF (z - 1), ?_⟩
  rw [e, whittakerFunction_smul_add₂ hk hl hE hL hc ht hF hF, sub_smul, one_smul, sub_add_cancel]

theorem whittakerFunction_translate {c : k} (F : GL (Fin n) (v.adicCompletion k) → ℂ) (x g : GL (Fin n) (v.adicCompletion k)) : PrincipalSeriesWhittakerFunction v c (fun y => F (y * x)) g = PrincipalSeriesWhittakerFunction v c F (g * x) := by
  unfold PrincipalSeriesWhittakerFunction; simp only [mul_assoc]

theorem inducedLevel_and_whittakerFunction_act (hk : LocalZetaFunction.CongruenceSubgroupConjugate) (hl : LocalZetaFunction.LocallyConstantOfHasLevel) (hE : LocalZetaFunction.WhittakerFunctionalExists) (hL : LocalZetaFunction.WhittakerFunctionalUniqueLinear) {c : k} (hc : c ≠ 0) {L : List ℂ} {t : v.adicCompletion k} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ht : t ≠ 0) (hF : IsInducedOfLevel v L t F)
    (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ) : (∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ IsInducedOfLevel v L t' (act μ F)) ∧ PrincipalSeriesWhittakerFunction v c (act μ F) = act μ (PrincipalSeriesWhittakerFunction v c F) := by
  induction μ using Finsupp.induction_linear with
  | zero =>
    have e : act (0 : GL (Fin n) (v.adicCompletion k) →₀ ℂ) F = (0 : ℂ) • F := by funext g; simp [act]
    have e' : act (0 : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (PrincipalSeriesWhittakerFunction v c F) = (0 : ℂ) • PrincipalSeriesWhittakerFunction v c F := by funext g; simp [act]
    rw [e, e']
    exact ⟨⟨t, ht, le_rfl, (inducedLevel_and_whittakerFunction_smul hk hl hE hL hc ht hF 0).1⟩, (inducedLevel_and_whittakerFunction_smul hk hl hE hL hc ht hF 0).2⟩
  | add μ ν h1 h2 =>
    obtain ⟨⟨t₁, a1, b1, c1⟩, w1⟩ := h1
    obtain ⟨⟨t₂, a2, b2, c2⟩, w2⟩ := h2
    have ea : ∀ φ : GL (Fin n) (v.adicCompletion k) → ℂ, act (μ + ν) φ = (1 : ℂ) • act μ φ + act ν φ := by
      intro φ; funext g
      show (μ + ν).sum _ = (1 : ℂ) * μ.sum _ + ν.sum _
      rw [Finsupp.sum_add_index' (by intro; simp) (by intro a b₁ b₂; ring), one_mul]
    rw [ea, ea]
    rcases le_total ‖t₁‖ ‖t₂‖ with h | h
    · exact ⟨⟨t₁, a1, b1, inducedLevel_smul_add c1 (inducedLevel_mono h c2) 1⟩, by rw [whittakerFunction_smul_add₂ hk hl hE hL hc a1 c1 (inducedLevel_mono h c2), w1, w2]⟩
    · exact ⟨⟨t₂, a2, b2, inducedLevel_smul_add (inducedLevel_mono h c1) c2 1⟩, by rw [whittakerFunction_smul_add₂ hk hl hE hL hc a2 (inducedLevel_mono h c1) c2, w1, w2]⟩
  | single y a =>
    obtain ⟨t', h0, hle, hI⟩ := exists_inducedLevel_translate hk ht hF y
    have e : ∀ φ : GL (Fin n) (v.adicCompletion k) → ℂ, act (Finsupp.single y a) φ = a • fun g => φ (g * y) := by
      intro φ; funext g; simp [act]
    rw [e, e]
    refine ⟨⟨t', h0, hle, (inducedLevel_and_whittakerFunction_smul hk hl hE hL hc h0 hI a).1⟩, ?_⟩
    rw [(inducedLevel_and_whittakerFunction_smul hk hl hE hL hc h0 hI a).2]
    congr 1; funext g; exact whittakerFunction_translate F y g

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.WhittakerFunctionalExists → LocalZetaFunction.WhittakerFunctionalUniqueLinear → LocalIntertwining.LocalWhittakerFunctionProperties := by
  intro _ _ _ _ hl hk _ _ _ _ _ _ _ _ _ hE hL k _ _ v n c L t F hc ht hF
  refine ⟨spec hk hE hc ht hF, fun y g hy => ?_, fun κ hκ hκ' g => ?_, cont hl ht hF, fun x => ⟨exists_inducedLevel_translate hk ht hF x, whittakerFunction_translate F x⟩, fun F' z hF' => ⟨inducedLevel_smul_add hF hF' z, whittakerFunction_smul_add₂ hk hl hE hL hc ht hF hF' z⟩, inducedLevel_and_whittakerFunction_act hk hl hE hL hc ht hF⟩
  · have h1 := spec hk hE hc ht hF g
    have h2 := spec hk hE hc ht hF (y * g)
    have h3 := (hL k v n c _ (fun x => F (x * g)) _ 0 0 (continuous_translate_of_inducedLevel hl ht hF g) (continuous_translate_of_inducedLevel hl ht hF g) h1).2.2 y hy
    have e : (fun x => F (x * y * g)) = fun x => F (x * (y * g)) := by funext x; rw [mul_assoc]
    rw [e] at h3
    exact (hL k v n c _ (fun x => F (x * g)) _ _ 0 (continuous_translate_of_inducedLevel hl ht hF (y * g)) (continuous_translate_of_inducedLevel hl ht hF g) h2).1 h3
  · unfold PrincipalSeriesWhittakerFunction
    have e : (fun x => F (x * (g * κ))) = fun x => F (x * g) := by
      funext x; rw [← mul_assoc]; exact hF.2 κ ⟨hκ, hκ'⟩ (x * g)
    rw [e]

end GeneralLinearForms.Proofs₂.LocalWhittakerLinearity
