import Gln.ArtinConjecture.GaloisFields.Statements.Adeles.AntiInvariantHaarMeasure
import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.LocalNormContinuity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem delta_ne_zero : Q.δv ≠ 0 := by
  unfold QL.δv
  exact (map_ne_zero _).2 G.δne

theorem sigma_delta_eq_neg : Q.σ Q.δv = - Q.δv := by
  unfold QL.δv
  rw [Q.ext, G.δσ, map_neg]


theorem tr_f (a : Q.y.K) : Q.e.tr (Q.e.f a) = 2 * a := by
  have h := Q.deg2
  unfold LocalCorrespondence.Ext.deg at h
  unfold LocalCorrespondence.Ext.tr
  letI := Q.e.f.toAlgebra
  rw [show Q.e.f a = algebraMap Q.y.K Q.x.K a from rfl, Algebra.trace_algebraMap, h, nsmul_eq_mul]
  norm_num

theorem rho_emb (b : Q.y.K) : rho Q (Q.δv * Q.e.f b) = b := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure.rho
  rw [mul_comm Q.δv, mul_assoc, mul_inv_cancel₀ (delta_ne_zero Q), mul_one, tr_f]
  field_simp

theorem emb_rho (z : Q.x.K) (hz : Q.σ z = -z) : Q.δv * Q.e.f (rho Q z) = z := by
  have hfix : Q.σ (z * Q.δv⁻¹) = z * Q.δv⁻¹ := by
    rw [map_mul, map_inv₀, hz, sigma_delta_eq_neg, neg_mul, inv_neg, mul_neg, neg_neg]
  obtain ⟨a, ha⟩ := (Q.fix _).1 hfix
  have hr : rho Q z = a := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure.rho
    rw [← ha, tr_f]
    field_simp
  rw [hr, ha, mul_comm, mul_assoc, inv_mul_cancel₀ (delta_ne_zero Q), mul_one]

theorem tr_cont : Continuous Q.e.tr := by
  unfold LocalCorrespondence.Ext.tr
  letI := Q.e.f.toAlgebra
  letI : NontriviallyNormedField Q.y.K := ArtinGaloisProofs.rks_nu.nontriviallyNormedFieldStructure Q.v
  by_cases hfin : Module.Finite Q.y.K Q.x.K
  · let b := Module.finBasis Q.y.K Q.x.K
    have : ContinuousSMul Q.y.K Q.x.K := ⟨by
      show Continuous fun p : Q.y.K × Q.x.K => Q.e.f p.1 * p.2
      exact (Q.e.cont.comp continuous_fst).mul continuous_snd⟩
    have hc : ∀ i, Continuous (b.coord i) := fun i => LinearMap.continuous_of_finiteDimensional _
    have : (fun a => Algebra.trace Q.y.K Q.x.K a) = fun a => (Algebra.leftMulMatrix b a).trace :=
      funext fun a => Algebra.trace_eq_matrix_trace b a
    rw [this]
    refine continuous_finset_sum _ fun i _ => ?_
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, ← Module.Basis.coord_apply]
    exact (hc i).comp (continuous_id.mul continuous_const)
  · simp only [Algebra.trace_eq_zero_of_not_exists_basis _ (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))]
    exact continuous_const

theorem rho_cont : Continuous (rho Q) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure.rho
  exact ((tr_cont Q).comp (continuous_id.mul continuous_const)).div_const _

end ArtinGaloisProofs.GlobalIntegralFactorisation
