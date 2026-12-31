import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ClosureUnderAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.HeckeCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.LinearityWithLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.LocalZetaClassSpan
open GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrenceExistence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem class_act_of_ne_zero (hc : AdelicAnalysis.St_cmp) (havg : AdelicAnalysis.St_avg) (cusp : AdelicAnalysis.St_cusp) (cos : SymmetricFunctions.St_cos) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (φ : G k f.n → ℂ) (S : Finset (Pl k)) (μ : G k f.n →₀ ℂ)
    (hCl : InCuspidalClass f φ) (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) (h0 : act μ φ ≠ 0) : InCuspidalClass f (act μ φ) := by
  have C := hc k f.n
  obtain ⟨hcf, hsame, M₀, hM₀, hL₀⟩ := id hCl
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
  have cu := (cusp k f.n _).1 hcf
  have eb : act μ ⇑φb = ⇑(GroupAlgebraOperator₂ μ φb) := (coe_Tb_eq_act μ φb).symm
  have sat : ∀ v ∉ S, ∀ a, Sat v ⇑φb a → Sat v (act μ ⇑φb) a := fun v hv a ha => by
    refine ⟨ha.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · unfold act
      exact Finsupp.sum_congr fun y hy => by rw [mul_assoc, ← comm_off C (hμ y hy) hv, ← mul_assoc, ha.2.1 κ hκ]
    · have fin := orbit_fin cos v i ϖ hϖ hi
      have e : ∀ F : G k f.n → ℂ, ∀ g, hecke v (blockScalarDiagonal i ϖ) F g = ∑ h ∈ fin.toFinset, F (g * finitePlaceEmbedding v h.out) := fun F g => finsum_mem_eq_finite_toFinset_sum _ fin
      rw [e]
      unfold act Finsupp.sum
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have := ha.2.2 ϖ hϖ i hi (g * y)
      rw [e] at this
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun h _ => by rw [mul_assoc, ← comm_off C (hμ y hy) hv, ← mul_assoc], this]
      ring
  have cf : IsCuspForm (act μ ⇑φb) := by
    refine (cusp k f.n _).2 (by rw [eb]; exact (GroupAlgebraOperator₂ μ φb).continuous) ⟨fun γ g hγ => ?_, fun i hi hn g => ?_⟩ (fun z => ?_) ⟨‖GroupAlgebraOperator₂ μ φb‖, fun g => by rw [eb]; exact (GroupAlgebraOperator₂ μ φb).norm_coe_le_norm g⟩ h0
    · unfold act
      exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, cu.1 γ _ hγ]
    · have A := havg k (Blk f.n i)
      have ic : ∀ y, IntegrableOn (fun x : Blk f.n i → Ad k => μ y * φb (uni x * g * y)) (Set.univ.pi fun _ => D0 k) (muP k (Blk f.n i)) := fun y =>
        A.int _ (continuous_const.mul (φb.continuous.comp (((uni_cont i).mul continuous_const).mul continuous_const)))
      unfold RankinSelbergDefinitions.avg act Finsupp.sum
      rw [integral_finset_sum _ fun y _ => ic y]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [integral_const_mul]
      have := cu.2 i hi hn (g * y)
      unfold RankinSelbergDefinitions.avg at this
      simp only [← mul_assoc] at this
      rw [this, mul_zero]
    · obtain ⟨c, hc'⟩ := hcf.cen z
      refine ⟨c, fun g => ?_⟩
      unfold act
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, hc']; ring
  obtain ⟨M, hM, hL⟩ := lvl_univ C M₀ μ fun y hy => (hμ y hy).1
  refine ⟨cf, ?_, M, hM, hL _ hL₀⟩
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [hsame, this] with v ⟨a, h1, h2⟩ hv
  exact ⟨a, h1, sat v hv a h2⟩

theorem exists_act_eq_of_mem_translateSpan (S : Finset (Pl k)) (φ ψ : G k n → ℂ) (h : ψ ∈ spn S φ) : ∃ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧ ψ = act μ φ := by
  refine Submodule.span_induction (p := fun ψ _ => ∃ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧ ψ = act μ φ) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨Finsupp.single y 1, fun z hz => ?_, ?_⟩
    · have : z = y := by simpa using Finsupp.support_single_subset hz
      rw [this]; exact hy
    · funext g; rw [act_eq_linearCombination, Finsupp.linearCombination_single]; simp
  · exact ⟨0, fun y hy => absurd hy (by simp), by funext g; simp [act]⟩
  · rintro a b - - ⟨μ, hμ, rfl⟩ ⟨μ', hμ', rfl⟩
    refine ⟨μ + μ', fun y hy => ?_, ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
      · exact hμ y h
      · exact hμ' y h
    · funext g; rw [act_eq_linearCombination, map_add, ← act_eq_linearCombination, ← act_eq_linearCombination]; rfl
  · rintro c a - ⟨μ, hμ, rfl⟩
    refine ⟨c • μ, fun y hy => hμ y (Finsupp.support_smul hy), ?_⟩
    funext g; rw [act_eq_linearCombination, map_smul, ← act_eq_linearCombination]; rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_avg → AdelicAnalysis.St_cusp → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → ClassAdmissibility.ClassFiniteTranslateCombination → LocalZetaFunction.ClassClosedUnderSpan := by
  intro _ havg hcusp hcmp _ _ _ _ _ _ _ _ _ k _ _ _ f φ ψ S hCl hψ hψ0
  obtain ⟨μ, hμ, rfl⟩ := exists_act_eq_of_mem_translateSpan S φ ψ hψ
  exact class_act_of_ne_zero hcmp havg hcusp GeneralLinearForms.Proofs₂.SymmetricHeckeCosets.main k f φ S μ hCl hμ hψ0

end GeneralLinearForms.Proofs₂.LocalZetaClassSpan
