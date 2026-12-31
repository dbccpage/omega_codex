import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.CentralElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckePolynomialOperator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.ClosurePreservation (avg_sum cont_row)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ} [AdeleTopologyProperties k]

theorem contF {F : G k (m + 1) → ℂ} (hF : Continuous F) (g : G k (m + 1)) :
    Continuous fun x : Fin m → Ad k => F (EigenvectorFromZeros.row x * g) := hF.comp (cont_row.mul continuous_const)

theorem periodic_row_mul (K : AdelicBasicFacts) {F : G k (m + 1) → ℂ} (hi : IsInvariantRationalUnipotentFromRow (m + 1) F) (g : G k (m + 1)) :
    Per fun x : Fin m → Ad k => F (EigenvectorFromZeros.row x * g) := by
  intro ξ x
  show F (EigenvectorFromZeros.row (ra ξ + x) * g) = F (EigenvectorFromZeros.row x * g)
  rw [row_add K, mul_assoc]
  have : (EigenvectorFromZeros.row (ra ξ) : G k (m + 1)) = rat (EigenvectorFromZeros.row ξ) := (GeneralLinearForms.Proofs₂.GluingDensity.row_map _ ξ).symm
  rw [this]
  exact hi _ _ (fun a b ha _ => absurd a.2 (by omega))

theorem mU_left (K : AdelicBasicFacts) {F : G k (m + 1) → ℂ} (hF : Continuous F) (hi : IsInvariantRationalUnipotentFromRow (m + 1) F) (y : Fin m → Ad k) (g : G k (m + 1)) :
    mU F (EigenvectorFromZeros.row y * g) = mU F g := by
  unfold mU
  rw [← (K.avg k (Fin m)).shift (fun x => F (EigenvectorFromZeros.row x * g)) y (contF hF g) (periodic_row_mul K hi g)]
  congr 1; funext x; rw [row_add K, mul_assoc]

theorem sat_mU (K : AdelicBasicFacts) {F : G k (m + 1) → ℂ} (hF : Continuous F) {u : Pl k} {a : Multiset ℂ} (h : Sat u F a) : Sat u (mU F) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · unfold mU; congr 1; funext x; rw [← mul_assoc, h.2.1 κ hκ]
  · have hf := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin K.cos k u (m + 1) i ϖ hϖ hi
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
    have e := avg_sum K.avg hf.toFinset (fun _ => 1)
      (fun y (x : Fin m → Ad k) => F (EigenvectorFromZeros.row x * (g * finitePlaceEmbedding u y.out))) (fun y _ => contF hF _)
    simp only [one_mul] at e
    have e2 : ∀ (C : ℂ) (f : (Fin m → Ad k) → ℂ), C * avg f = avg fun x => C * f x := by
      intro C f; unfold avg; rw [integral_const_mul]
    unfold mU
    rw [← e, e2]
    congr 1; funext x
    have h2 := h.2.2 ϖ hϖ i hi (EigenvectorFromZeros.row x * g)
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at h2
    rw [← h2]; exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc]

theorem main : AdelicBasicFactsHold → GodementJacquet.St_pol → GammaMultiplicativity.DualSatakeParametersInverse → UniversalHeckePolynomialExists := by
  intro K hP hM k _ _ _ _ m u ϖ a hϖ h0
  obtain ⟨P, hP0, hPP⟩ := hP k u m 1 ϖ (a.map (·⁻¹)) hϖ
  refine ⟨P, hP0, fun F hF hi hs g hg => ?_⟩
  have hΘ := hPP (mU F ∘ transposeInverse₃) (fun X y => ?_) (hM k (m + 1) u (mU F) a (sat_mU K hF hs) h0) (transposeInverse₃ g)
  · unfold mU
    simp only [Polynomial.sum_def] at hΘ ⊢
    rw [avg_sum K.avg P.support P.coeff (fun j x => F (EigenvectorFromZeros.row x * g * uh (finitePlaceEmbedding u (blockScalarDiagonal m ϖ⁻¹ ^ j))))
      (fun j _ => hF.comp ((cont_row.mul continuous_const).mul continuous_const))]
    rw [← hΘ]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    show _ = mU F (transposeInverse₃ (_ ^ j * transposeInverse₃ g))
    rw [tmul K, transposeInv_transposeInv K, inverseTranspose_pow K, transposeInv_localEmbed K, transposeInv_partialScalar₂]
    unfold mU; congr 1; funext x; rw [mul_assoc, mul_central_pow_eq_central_pow_mul K u _ j g hg]
  · show mU F (transposeInverse₃ (uni X * y)) = mU F (transposeInverse₃ y)
    obtain ⟨z, hz⟩ := exists_transposeInv_unipotent_eq_row X
    rw [tmul K, hz, mU_left K hF hi]

end GeneralLinearForms.Proofs₂.HeckePolynomialOperator
