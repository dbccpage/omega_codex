import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SpectralBounds.DerivativeBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenfunctionFirstDerivativeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet.EigenfunctionDerivativeBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem wj2 (j : GL (Fin n) ℝ →* G k n) (u : G k n → ℂ) (a b c d : Fin n) (g : G k n) :
    wj j [(a, b), (c, d)] u g = elementaryLieDerivative j a b (elementaryLieDerivative j c d u) g := by
  rw [wordDerivAlong_eq_wordDeriv_restriction]
  show elementaryLieDerivative (MonoidHom.id _) a b (elementaryLieDerivative (MonoidHom.id _) c d (pl j u g)) 1 = _
  rw [elementaryDeriv_restriction, elementaryDeriv_restriction]
  simp [pl]

theorem core [AdeleTopologyProperties k] [IsFiniteMeasure (mu0 k n)] (j : GL (Fin n) ℝ →* G k n) (u : G k n → ℂ) (c : ℂ)
    (hb : ∀ w, IsBoundedAutomorphicScalarFixed (wj j w u))
    (h2 : ∀ g, glLaplacian j u g = c * u g)
    (h3 : ∀ a b, wj j [(a, b)] u = wj j [(b, a)] u)
    (h4 : ∀ p q, ip (wj j [q, p] u) u = -ip (wj j [p] u) (wj j [q] u)) :
    ∑ p : Fin n × Fin n, n2 (wj j [p] u) = 2 * c.re * n2 u := by
  have hu : IsBoundedAutomorphicScalarFixed u := by have := hb []; rwa [wordDerivAlong_nil] at this
  have hs := sum_pairing_eq_integral Finset.univ (fun p : Fin n × Fin n => wj j [(p.1, p.2), (p.2, p.1)] u) u (fun p => hb _) hu
  have e : ∀ g, (∑ p : Fin n × Fin n, wj j [(p.1, p.2), (p.2, p.1)] u g) = -2 * c * u g := by
    intro g
    rw [Fintype.sum_prod_type]
    simp only [wj2]
    have := h2 g
    unfold glLaplacian at this
    linear_combination (-2 : ℂ) * this
  simp only [e, mul_assoc] at hs
  rw [integral_const_mul, integral_const_mul] at hs
  rw [show (∫ g, u g * conj (u g) ∂mu0 k n) = ip u u from rfl, pairing_self_eq_normSq] at hs
  have hB : ∀ p : Fin n × Fin n, ip (wj j [(p.1, p.2), (p.2, p.1)] u) u = -(n2 (wj j [p] u) : ℂ) := fun p => by
    rw [h4, h3 p.2 p.1, pairing_self_eq_normSq]
  simp only [hB] at hs
  have h := congrArg Complex.re hs
  simp only [Complex.re_sum, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero, Finset.sum_neg_distrib, Complex.neg_im] at h
  norm_num at h
  linarith

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → GodementJacquet.St_so → GodementJacquet.RealPlaceIntegrationByParts → LaplaceEigenvalueReductionAlongMap → LaplaceEigenfunctionEnergyEstimate := by
  intro hslz hso hibp _ n C hn
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro k _ _ _ _ τ e u c hS hR hL hC p
  have := (hslz k n hn).1
  have K := core (infinitePlaceEmbedding _ e) u c hS.2 hL.2 (sym _ hso hS.1 hR)
    (fun p q => by
      have h := (hibp k n τ e u u hn hS).1 p
      rw [← h.2 q]
      exact (hibp k n τ e _ u hn h.1).2 hS q)
  have h1 := Finset.single_le_sum (f := fun p => n2 (wj (infinitePlaceEmbedding _ e) [p] u)) (fun p _ => n2_nonneg _)
    (Finset.mem_univ p)
  have h2 : c.re ≤ |C| := (Complex.re_le_norm c).trans (hC.trans (le_abs_self C))
  have h3 := mul_le_mul_of_nonneg_right h2 (n2_nonneg u)
  linarith

end GeneralLinearForms.Proofs₂.EigenfunctionFirstDerivativeBound
