import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.HalfPlaneBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.DominatedSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ConjugationScaling
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.QuotientMeasure.RightInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.PeriodFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.DeterminantContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def orbit_fin cont_act inv_act moderateGrowth_act₂)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance (invTranspose_mul₁₂ invTranspose_rational)

namespace GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem sat_act (hc : St_cmp) (hcos : St_cos) {w : Pl k} (μ : G k n →₀ ℂ)
    (hμ : ∀ y ∈ μ.support, gv w y = 1) {φ : G k n → ℂ} {a : Multiset ℂ} (h : Sat w φ a) : Sat w (act μ φ) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [act_def, act_def]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mul_assoc, ← comm1 hc (hμ y hy), ← mul_assoc, h.2.1 κ hκ]
  · have hf := orbit_fin hcos w i ϖ hϖ hi
    simp only [hecke, act_def]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have := h.2.2 ϖ hϖ i hi (g * y)
    simp only [hecke] at this
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this
    rw [mul_left_comm, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc g, ← comm1 hc (hμ y hy), ← mul_assoc]

theorem act_comp_transposeInv {R : Type} [CommRing R] (μ : GL (Fin n) R →₀ ℂ) (φ : GL (Fin n) R → ℂ) : act μ φ ∘ transposeInverse₃ = act (μ.mapDomain transposeInverse₃) (φ ∘ transposeInverse₃) := by
  funext g
  simp only [Function.comp, act]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intro a b c; ring)]
  simp [invTranspose_mul₁₂, GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.transposeInv_transposeInv₆]

theorem supp_map {α β : Type} (f : α → β) (μ : α →₀ ℂ) (P : β → Prop) (h : ∀ y ∈ μ.support, P (f y)) : ∀ y ∈ (μ.mapDomain f).support, P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
  exact h x hx

theorem gg_linear_combination (hS : GaugeLinearCombination) {ι : Type} (s : Finset ι) (A : ι → G k m → ℂ) (a : ι → ℂ) (B : G k m → ℂ) (hB : IsGaugeDominated B) (h : ∀ i ∈ s, IsGaugeDominated (A i)) :
    IsGaugeDominated fun x => ∑ i ∈ s, a i * A i x := by
  induction s using Finset.induction_on with
  | empty =>
    have := hS k m B B 0 0 hB hB
    simpa using this
  | insert i s hi ih =>
    have := hS k m (A i) _ (a i) 1 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using this

theorem gaugeBound_whittakerCoeff_act [AdeleTopologyProperties k] (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hS : GaugeLinearCombination) (c : k) (Φ : G k (m + 1) → ℂ) (hΦ : Continuous Φ)
    (h : ∀ y, glInfiniteComponent y = 1 → IsGaugeDominated fun x => co c 0 Φ (up m.le_succ x * y)) (μ : G k (m + 1) →₀ ℂ) (hμ : ∀ y ∈ μ.support, glInfiniteComponent y = 1) :
    ∀ y, glInfiniteComponent y = 1 → IsGaugeDominated fun x => co c 0 (act μ Φ) (up m.le_succ x * y) := by
  intro y hy
  rw [hL k (m + 1) c 0 μ Φ hΦ]
  simp only [act_def]
  refine gg_linear_combination hS _ (fun z x => co c 0 Φ (up m.le_succ x * y * z)) _ _ (h 1 (map_one _)) fun z hz => ?_
  have := h (y * z) (by rw [map_mul, hy, hμ z hz, one_mul])
  simpa [mul_assoc] using this

theorem moderateGrowth_comp_transposeInv (hu : ReductionTheoryDef5) (Ht : St_ht) [AdeleTopologyProperties k] {r : ℕ} {φ : G k n → ℂ} (h : HasModerateGrowthOfOrder r φ) : HasModerateGrowthOfOrder r (φ ∘ transposeInverse₃) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h.1.comp (hu k n).2.1, C * (n + 1) ^ r, fun g => ?_⟩
  have h1 := ((Ht k n).one g)
  have h0 : 0 ≤ hh (transposeInverse₃ g) := le_trans zero_le_one ((Ht k n).one (transposeInverse₃ g)).1
  have hC0 : 0 ≤ C := by
    have := le_trans (norm_nonneg _) (hC g)
    have hp : 0 < hh g ^ r := pow_pos (lt_of_lt_of_le zero_lt_one h1.1) r
    exact nonneg_of_mul_nonneg_left this hp
  calc ‖φ (transposeInverse₃ g)‖ ≤ C * hh (transposeInverse₃ g) ^ r := hC _
    _ ≤ C * (((n : ℝ) + 1) * hh g) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1.2.2.1 r) hC0
    _ = C * (n + 1) ^ r * hh g ^ r := by rw [mul_pow]; ring

theorem invariant_comp_transposeInv₂ (hm : St_mat) {φ : G k n → ℂ} (h : IsInvariantRationalUnipotentFromRow n φ) : IsInvariantRationalUnipotentFromRow n (φ ∘ transposeInverse₃) := by
  intro γ g _
  show φ (transposeInverse₃ (rat γ * g)) = φ (transposeInverse₃ g)
  rw [invTranspose_mul₁₂, invTranspose_rational]
  exact h _ _ ((hm k n).z0 _).2.2.2.2.1

theorem tw_comp_inverseTranspose (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) : tw (Ξ ∘ transposeInverse₃) (ci χ) = tw Ξ χ ∘ transposeInverse₃ := by
  funext x
  simp only [GammaMultiplicativity.tw, Function.comp, GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.det_invTranspose₂]
  rfl

theorem moderateGrowth_twist₂ {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {r : ℕ} {Ξ : G k m → ℂ} (h : HasModerateGrowthOfOrder r Ξ) : HasModerateGrowthOfOrder r (tw Ξ χ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h.1.mul (hχ.cont.comp GeneralLinearForms.Proofs₂.DeterminantContinuity.cont_det), C, fun g => ?_⟩
  simp only [GammaMultiplicativity.tw, norm_mul, hχ.abs, mul_one]
  exact hC g

theorem inv_tw {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {Ξ : G k m → ℂ} (h : IsInvariantRationalUnipotentFromRow m Ξ) : IsInvariantRationalUnipotentFromRow m (tw Ξ χ) := by
  intro γ g hγ
  simp only [GammaMultiplicativity.tw]
  rw [h γ g hγ, map_mul, map_mul]
  have : GeneralLinearGroup.det (rat γ : G k m) = Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) :=
    Units.ext (GeneralLinearForms.Proofs₂.BandIdentityComparison.map_det (algebraMap k (Ad k)) γ).symm
  rw [this, hχ.triv, one_mul]

end GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation
