import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConjugateVectorLocalFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ClosureUnderAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ClassComplexConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem esymm_conj (a : Multiset ℂ) (i : ℕ) : (a.map conj).esymm i = conj (a.esymm i) := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp [Multiset.prod_hom]

theorem psi_neg (h : AdditiveCharacterProperties₂ k) (y : Ad k) : psi (-y) = conj (psi y) := by
  have e1 : psi y * psi (-y) = 1 := by rw [← h.add, add_neg_cancel, h.zero]
  have e2 := h.conj y
  have p0 : psi y ≠ 0 := left_ne_zero_of_mul_eq_one e1
  exact mul_left_cancel₀ p0 (e1.trans e2.symm)

theorem avg_conj [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) : RankinSelbergDefinitions.avg (fun x => conj (F x)) = conj (RankinSelbergDefinitions.avg F) := by
  unfold RankinSelbergDefinitions.avg
  exact integral_conj

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SymmetricFunctions.St_cos → ConjugateVectorParameters := by
  intro _ _ _ hψ' _ _ _ _ _ _ cos k _ _ _ n c η S A w hη hw
  have hψ := ps_of hψ' k
  have hs : ∀ g, (star w : AdelicBoundedContinuous k n) g = conj (w g) := fun g => rfl
  refine ⟨((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ).comp η, star w, ⟨Complex.continuous_conj.comp hη.cont, fun z => ?_, fun x => ?_⟩, hs, ⟨⟨fun γ g hγ => ?_, fun i hi hn g => ?_⟩, fun z g => ?_, fun v hv => ?_⟩, ?_⟩
  · show ‖conj (η z)‖ = 1
    rw [RCLike.norm_conj, hη.abs]
  · show conj (η _) = 1
    rw [hη.triv, map_one]
  · rw [hs, hs, hw.1.1 γ g hγ]
  · simp only [hs]
    rw [avg_conj, hw.1.2 i hi hn g, map_zero]
  · rw [hs, hs, hw.2.1, map_mul]; rfl
  · obtain ⟨s1, s2, s3⟩ := hw.2.2 v hv
    refine ⟨by show ((A v).map conj).card = n; rw [Multiset.card_map, s1], fun κ hκ g => by rw [hs, hs, s2 κ hκ], fun ϖ hϖ i hi g => ?_⟩
    have fin := orbit_fin cos v i ϖ hϖ hi
    have e : ∀ F : G k n → ℂ, ∀ g, hecke v (blockScalarDiagonal i ϖ) F g = ∑ h ∈ fin.toFinset, F (g * finitePlaceEmbedding v h.out) := fun F g => finsum_mem_eq_finite_toFinset_sum _ fin
    have := s3 ϖ hϖ i hi g
    rw [e] at this ⊢
    simp only [hs]
    rw [← map_sum, this, map_mul, map_mul, map_pow, Complex.conj_ofReal]
    show _ = _ * ((A v).map conj).esymm i * _
    rw [esymm_conj]
  · have key : ∀ j g, coF (-c) (⇑(star w : AdelicBoundedContinuous k n)) j g = conj (coF c ⇑w j g) := fun j => by
      induction j with
      | zero => exact hs
      | succ j ih =>
        intro g
        show step (-c) _ (coF (-c) _ j) g = conj (step c _ (coF c _ j) g)
        unfold step
        rw [← avg_conj]
        congr 1
        funext x
        rw [ih, map_mul, map_neg, neg_mul, psi_neg hψ]
    exact fun p g => key _ g

end GeneralLinearForms.Proofs₂.ClassComplexConjugation
