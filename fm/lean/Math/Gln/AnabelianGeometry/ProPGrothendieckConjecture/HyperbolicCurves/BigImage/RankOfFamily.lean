import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Kronecker
theorem finrank_span_le_off_minor_zeros {K Z V I : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (Λ : Subalgebra K (Z → K)) (S : Set I) (F : I → Z → V)
    (H : ∀ n ∈ S, ∀ l : Module.Dual K V, (fun ζ => l (F n ζ)) ∈ Λ) (ψ : Z) :
    ∃ δ ∈ Λ, δ ψ ≠ 0 ∧ ∀ ζ, δ ζ ≠ 0 → Module.finrank K (Submodule.span K ((F · ψ) '' S)) ≤ Module.finrank K (Submodule.span K ((F · ζ) '' S)) := by
  obtain ⟨f, f1, -, f3⟩ := Submodule.exists_fun_fin_finrank_span_eq K ((F · ψ) '' S)
  choose n n1 n2 using f1
  obtain ⟨φ, hφ⟩ := (Fintype.linearCombination K f).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 f3.fintypeLinearCombination_injective)
  let M : Matrix _ _ Λ := .of fun k l => ⟨_, H _ (n1 k) ((LinearMap.proj l).comp φ)⟩
  have ev : ∀ ζ, M.det.1 ζ = (M.map (·.1 ζ)).det := fun ζ => ((Pi.evalAlgHom K _ ζ).comp Λ.val).map_det M
  refine ⟨_, M.det.2, ?_, fun ζ d => ?_⟩
  · rw [ev, show M.map (·.1 ψ) = 1 from Matrix.ext fun k l => by
      have := congrFun (LinearMap.congr_fun hφ (Pi.single k 1)) l
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, ← n2 k] at this
      exact this.trans (by simp [Matrix.one_apply, Pi.single_apply, eq_comm])]
    simp
  · have li : LinearIndependent K fun k => (⟨F (n k) ζ, Submodule.subset_span ⟨_, n1 k, rfl⟩⟩ : Submodule.span K ((F · ζ) '' S)) :=
      .of_comp (φ.comp (Submodule.subtype _)) (Matrix.linearIndependent_rows_of_det_ne_zero (ev ζ ▸ d : (M.map (·.1 ζ)).det ≠ 0))
    simpa using li.fintype_card_le_finrank
theorem bigImageGeneric_holds : BigImageGeneric := by
  obtain ⟨qe, qw, qv, qc, -⟩ := j_Y
  intro p _ Y S O h x hs ch r i e N ψ b
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S qe qw qv qc hs ch (fun i j u => kc_apply_mem_la qe S hs ch qw i j) i
  obtain ⟨δ, d0, d1, d2⟩ := finrank_span_le_off_minor_zeros (AnalyticFunctionAlgebra₂ p O) {n ∈ N | IsTrivialOnHoms p O n} (fun n (ζ : CharacterSpace₂ p O) => my O x i e n ζ.1 ⊗ₖ (my O x i e n ζ.1).adjugateᵀ) (fun n m l => by
    obtain ⟨a, ha⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H m.2
    convert sum_mem fun j (_ : j ∈ Finset.univ) => sum_mem fun k (_ : k ∈ Finset.univ) => (AnalyticFunctionAlgebra₂ p O).smul_mem ((a ⊗ₖ a.adjugateᵀ) j k).2 (l (Matrix.single j k 1)) using 1
    funext ζ
    have c : (a.map (·.1 ζ)).adjugate = a.adjugate.map (·.1 ζ) := (((Pi.evalAlgHom ℂ_[p] _ ζ).comp (AnalyticFunctionAlgebra₂ p O).val).map_adjugate a).symm
    rw [← ha, c, Matrix.matrix_eq_sum_single (a.map _ ⊗ₖ _)]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rfl) ψ
  refine ⟨_, mul_mem (sub_mem (H.W (x i)) (one_mem _)) d0, fun z => mul_ne_zero (sub_ne_zero.2 b.1) d1 (congrFun z ψ), fun ζ _ d => ⟨sub_ne_zero.1 (left_ne_zero_of_mul d), ?_⟩⟩
  have := b.2
  rw [HasMaximalConjugationSpan, Set.image_image] at this ⊢
  exact this.trans (d2 ζ (right_ne_zero_of_mul d))
end ProPGrothendieck.HyperbolicCurves
