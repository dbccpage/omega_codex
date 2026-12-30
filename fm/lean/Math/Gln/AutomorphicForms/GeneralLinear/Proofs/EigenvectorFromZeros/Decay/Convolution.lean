import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.ConvolutionCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DecayConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le lint intg)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem cmE (hc : St_cmp) {y : G k (m + 1)} (hy : glInfiniteComponent y = 1) (x : GL (Fin (m + 1)) (EE k)) : y * jE x = jE x * y :=
  GeneralLinearForms.Proofs₂.ClosurePreservation.comm hc (Or.inl hy) fun v => Or.inr (((hc k (m + 1)).jE x).2 v)

theorem tr (hc : St_cmp) (ν : Measure (GL (Fin (m + 1)) (EE k))) (κ : GL (Fin (m + 1)) (EE k) → ℂ) {F : G k (m + 1) → ℂ}
    {y : G k (m + 1)} (hy : glInfiniteComponent y = 1) (h : ∀ g, F (g * y) = F g) (g : G k (m + 1)) :
    cvE ν κ F (g * y) = cvE ν κ F g := by
  unfold cvE
  congr 1; funext x
  rw [mul_assoc, cmE hc hy, ← mul_assoc, h]

theorem sat (hc : St_cmp) (hs : St_cos) (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) {r : ℕ}
    {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ)
    (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) {F : G k (m + 1) → ℂ} {C : ℝ} (hF : Continuous F)
    (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (v : Pl k) (a : Multiset ℂ) (h : Sat v F a) : Sat v (cvE ν κ F) a := by
  refine ⟨h.1, fun y hy g => tr hc ν κ ((hc k (m + 1)).jF v y).1 (h.2.1 y hy) g, fun ϖ hϖ i hi g => ?_⟩
  have hf := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin hs k v (m + 1) i ϖ hϖ hi
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
  unfold cvE
  rw [← integral_finset_sum _ (fun x _ => intg hc ht ν hF hb (g * finitePlaceEmbedding v x.out) hκ hfin), ← integral_const_mul]
  congr 1; funext x
  rw [← Finset.sum_mul]
  have h2 := h.2.2 ϖ hϖ i hi (g * jE x)
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at h2
  have e : ∑ y ∈ hf.toFinset, F (g * finitePlaceEmbedding v y.out * jE x) = ∑ y ∈ hf.toFinset, F (g * jE x * finitePlaceEmbedding v y.out) :=
    Finset.sum_congr rfl fun y _ => by rw [mul_assoc, cmE hc ((hc k (m + 1)).jF v _).1, ← mul_assoc]
  rw [e, h2]; ring

theorem main : AdelicBasicFactsHold → EisensteinSums.ArchimedeanHaarUnimodular → IntegrableKernelConvolution := by
  intro K hH k _ _ _ n r ν _ κ hn hκ hfin
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : SigmaFinite ν := ((hH k (m + 1)).2 ν inferInstance).2.2
  refine ⟨2 ^ r * (∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν).toReal, fun F C hF hb =>
    ⟨continuous_archConvolution K.cmp K.ht ν hκ hfin hF hb, norm_archConvolution_le K.ht ν hfin hb, fun j h γ g hγ => ?_, fun M h y g hy => ?_,
      sat K.cmp K.cos K.ht ν hκ hfin hF hb, fun t w h g => ?_, fun c p g => ?_⟩⟩
  · unfold cvE
    congr 1; funext x
    rw [mul_assoc, h γ _ hγ]
  · refine tr K.cmp ν κ (Units.ext ?_) (fun g => h y g hy) g
    have := norm_le_zero_iff.1 hy.1
    exact sub_eq_zero.1 this
  · unfold cvE
    rw [← integral_const_mul]
    congr 1; funext x
    rw [mul_assoc, h]; ring
  · exact congrFun (coefficient_archConvolution_comm K.cmp K.psi K.box K.avg K.ht ν c hκ hfin ⟨hF, C, hb⟩ (m + 1 - 1 - p)).2 g

end GeneralLinearForms.Proofs₂.DecayConvolution
