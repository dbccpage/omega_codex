import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientSatake
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep (cont_col continuous_lastEntry)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of avg_smul)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem step_sat (hcos : St_cos) (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (v : Pl k) (a : Multiset ℂ) (F : G k n → ℂ) (cF : Continuous F) (hs : Sat v F a) : Sat v (step c p F) a := by
  have hψ := ps_of hp k
  refine ⟨hs.1, fun κ hκ g => ?_, fun ϖ hϖ j hj g => ?_⟩
  · unfold step
    congr 1; funext x
    rw [← mul_assoc, hs.2.1 κ hκ]
  · obtain ⟨Uc, _, hbij⟩ := hcos k v n j ϖ hϖ hj
    have fin : (MulAction.orbit (KO v n) ((blockScalarDiagonal j ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
      rw [← hbij.image_eq]
      refine Set.Finite.image _ ?_
      refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_univ (α := Finset (Fin n))) fun I _ => ((Uc I).finite_toSet.image fun x => (I, x))) ?_
      rintro ⟨I, x⟩ hx
      exact Set.mem_biUnion (Set.mem_univ I) ⟨x, hx.2, rfl⟩
    unfold hecke
    rw [finsum_mem_eq_finite_toFinset_sum _ fin]
    unfold step avg
    have I : ∀ h : GL (Fin n) (v.adicCompletion k) ⧸ KO v n, IntegrableOn (fun x : Fin p → Ad k => F (RankinSelbergDefinitions.col p x * (g * finitePlaceEmbedding v h.out)) * conj (psi (algebraMap k _ c * lastEntry x))) (Set.univ.pi fun _ => D0 k) (muP k (Fin p)) := fun h =>
      (ha k (Fin p)).int _ ((cF.comp ((cont_col p).mul continuous_const)).mul (continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_lastEntry p)))))
    rw [← integral_finset_sum fin.toFinset (fun h _ => I h), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := hs.2.2 ϖ hϖ j hj (RankinSelbergDefinitions.col p x * g)
    unfold hecke at this
    rw [finsum_mem_eq_finite_toFinset_sum _ fin] at this
    simp only
    rw [← Finset.sum_mul, ← mul_assoc, ← this]
    congr 1
    exact Finset.sum_congr rfl fun h _ => by rw [mul_assoc]

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.St_cos → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicCoefficientProperties → FourierCoefficientKeepsSatake := by
  intro _ hcos hp ha _ _ _ k _ _ _ n c Φ p v a cΦ hs
  have : ∀ j, Continuous (coF c Φ j) ∧ Sat v (coF c Φ j) a := by
    intro j
    induction j with
    | zero => exact ⟨cΦ, hs⟩
    | succ j ih => exact ⟨GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.step_cont' hp ha c _ ih.1, step_sat hcos hp ha c _ v a _ ih.1 ih.2⟩
  exact (this _).2

end GeneralLinearForms.Proofs₂.FourierCoefficientSatake
