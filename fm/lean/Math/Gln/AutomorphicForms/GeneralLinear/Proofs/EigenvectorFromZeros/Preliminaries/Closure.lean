import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.Unimodularity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosurePreservation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem c_sat (c : St_cmp) (hc : St_cos) {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ)
    {F : G k (m + 1) → ℂ} {u : Pl k} (hu : u ∉ S') {a : Multiset ℂ} (h : Sat u F a) : Sat u (act μ F) a := by
  have hx : ∀ κ : GL (Fin (m + 1)) (u.adicCompletion k), ∀ v ∈ S', gv v (finitePlaceEmbedding u κ : G k (m + 1)) = 1 :=
    fun κ v hv => ((c k (m + 1)).jF u κ).2.2 v fun e => hu (e ▸ hv)
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · have := c_tr (F := F) c hμ (finitePlaceEmbedding u κ) (hx κ) 1 (fun g => by rw [h.2.1 κ hκ, one_mul]) g
    rwa [one_mul] at this
  · have hf := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin hc k u (m + 1) i ϖ hϖ hi
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
    simp only [act_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h2 := h.2.2 ϖ hϖ i hi (g * y)
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at h2
    rw [← Finset.mul_sum]
    have e : ∑ x ∈ hf.toFinset, F (g * finitePlaceEmbedding u x.out * y) = ∑ x ∈ hf.toFinset, F (g * y * finitePlaceEmbedding u x.out) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_assoc, comm_sup c hμ (hx _) hy, ← mul_assoc]
    rw [e, h2]; ring

theorem localCompactInvariance_act (c : St_cmp) {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ)
    {F : G k (m + 1) → ℂ} {u : Pl k} (hu : u ∉ S') (h : IsSmallerCompactInvariant u F) : IsSmallerCompactInvariant u (act μ F) := by
  intro κ hκ g
  have := c_tr (F := F) c hμ (uh (finitePlaceEmbedding u κ)) (fun v hv => by
    rw [localComponent_adelicBlockEmbed₂, ((c k m).jF u κ).2.2 v fun e => hu (e ▸ hv), map_one]) 1 (fun g => by rw [h κ hκ, one_mul]) g
  rwa [one_mul] at this

variable [AdeleTopologyProperties k]

theorem avg_sum (ha : St_avg) {ι α : Type} [Fintype ι] (s : Finset α) (c : α → ℂ) (f : α → (ι → Ad k) → ℂ)
    (hf : ∀ y ∈ s, Continuous (f y)) : avg (fun x => ∑ y ∈ s, c y * f y x) = ∑ y ∈ s, c y * avg (f y) := by
  unfold avg
  rw [integral_finset_sum _ fun y hy => ((ha k ι).int _ (hf y hy)).const_mul _]
  simp_rw [integral_const_mul]

theorem co_cont (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) {n : ℕ} {F : G k n → ℂ} (hF : Continuous F) :
    Continuous (co c p F) := by
  unfold co
  generalize n - 1 - p = j
  induction j with
  | zero => exact hF
  | succ j ih => exact GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.step_cont' hp ha c _ ih

theorem c_z00 (hp : St_psi) (ha : St_avg) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {S S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ}
    (hμ : IsSupportedOnEmbeddedSubgroup S' μ) {F : G k (m + 1) → ℂ} (hF : Continuous F) (c : k) (h : ColumnMeansVanishOn c (CentreMirabolicLocus S) F) :
    ColumnMeansVanishOn c (CentreMirabolicLocus S) (act μ F) := by
  intro p hp0 hpm g hg
  rw [hL k (m + 1) c p μ F hF]
  refine (avg_sum ha μ.support μ (fun y x => co c p F (col p x * g * y)) fun y _ =>
    (co_cont hp ha c p hF).comp (((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col p).mul continuous_const).mul continuous_const)).trans ?_
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h', rfl⟩ := (sup_inf hμ hy).2.2
  have := h p hp0 hpm (g * uh h') (locallyCentreMirabolic_mul_blockEmbed hg h')
  simp only [mul_assoc]
  rw [this, mul_zero]

theorem cont_row : Continuous (row : (Fin m → Ad k) → G k (m + 1)) :=
  GeneralLinearForms.Proofs₂.AdelicGLUnimodular.continuous_invTranspose₅.comp ((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col m).comp continuous_neg)

theorem c_mu (ha : St_avg) {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ}
    (hμ : IsSupportedOnEmbeddedSubgroup S' μ) {F : G k (m + 1) → ℂ} (hF : Continuous F) (u₁ : Pl k)
    (h : ∀ g, (∃ h, gv u₁ g = up m.le_succ h) → mU F g = 0) (g : G k (m + 1)) (hg : ∃ h, gv u₁ g = up m.le_succ h) :
    mU (act μ F) g = 0 := by
  refine (avg_sum ha μ.support μ (fun y x => F (row x * g * y)) fun y _ =>
    hF.comp ((cont_row.mul continuous_const).mul continuous_const)).trans ?_
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h', rfl⟩ := (sup_inf hμ hy).2.2
  obtain ⟨h0, e0⟩ := hg
  have := h (g * uh h') ⟨h0 * gv u₁ h', by rw [map_mul, map_mul, e0, localComponent_adelicBlockEmbed₂]⟩
  unfold mU at this
  simp only [mul_assoc]
  rw [this, mul_zero]

theorem main : AdelicBasicFactsHold → RecurrencesAndSeparation.CoefficientTranslationLinearity → TranslateSumsKeepGrowth := by
  intro K hL k _ _ _ _ m S S' μ c F _ hμ hF
  refine ⟨fun r h1 h2 => ⟨moderateGrowth_act K.ht μ h1, smoothGrowthCondition_act K.cmp K.ht hμ h2⟩, fun h γ g hγ => ?_, fun h z => ?_,
    fun u hu a h => c_sat K.cmp K.cos hμ hu h, fun u hu h => localCompactInvariance_act K.cmp hμ hu h,
    c_z00 K.psi K.avg hL hμ hF c, c_van hμ, fun x hx w h g => c_tr K.cmp hμ x hx w h g,
    fun u₁ h g hg => c_mu K.avg hμ hF u₁ h g hg⟩
  · rw [act_eq, act_eq]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, h γ _ hγ]
  · obtain ⟨w, hw⟩ := h z
    refine ⟨w, fun g => ?_⟩
    rw [act_eq, act_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, hw]; ring

end GeneralLinearForms.Proofs₂.ClosurePreservation
