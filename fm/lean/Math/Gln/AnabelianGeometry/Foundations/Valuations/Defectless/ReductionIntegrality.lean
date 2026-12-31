import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.IntegralCoefficients
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem aeval_mem_place₅ {κ E : Type} [Field κ] [Field E] [Algebra κ E] (Q : HPlace κ E) {s : E}
    (hs : s ∈ Q.1) (p : Polynomial κ) : aeval s p ∈ Q.1 := by
  rw [aeval_def, eval₂_eq_sum_range]
  exact sum_mem (fun k _ => Q.1.mul_mem _ _ (Q.2.1 _) (Q.1.pow_mem hs _))

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem cayleyHamilton_evalAtGenerators (x : F) (P : Polynomial (Polynomial Ω)) (hX : IsIntegralGenerator M x P)
    (G : Polynomial (Polynomial Ω)) :
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly).eval₂
      (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom (EvalAtGenerators M x G) = 0 := by
  have hCH : aeval (AdjoinRoot.mk P G)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective (AdjoinRoot.powerBasis' hX.1).basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly _
  set θ := AdjoinRoot.lift (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom x hX.2.2.1 with hθ
  have hθG : θ (AdjoinRoot.mk P G) = EvalAtGenerators M x G := AdjoinRoot.lift_mk _ _
  have hcomp : θ.comp (algebraMap (Polynomial Ω) (AdjoinRoot P)) =
      (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom := by
    ext q
    · simp [hθ, AdjoinRoot.algebraMap_eq]
    · simp [hθ, AdjoinRoot.algebraMap_eq]
  have h0 := congrArg θ hCH
  rw [aeval_def, Polynomial.hom_eval₂, map_zero, hθG, hcomp] at h0
  exact h0

theorem red_evalAtGenerators_mem_place (h0 : M0) (x : F) (P : Polynomial (Polynomial Ω)) (hX : IsIntegralGenerator M x P)
    (G : Polynomial (Polynomial Ω)) (hV : ∀ i, EvalAtGenerators M x G ∈ M.V i) (i : Fin M.n)
    (Q : HPlace κ (M.Fb i)) (hQ : M.red i M.t ∈ Q.1) : M.red i (EvalAtGenerators M x G) ∈ Q.1 := by
  obtain ⟨i0⟩ := nonempty_fin_n_of_M0 M h0
  obtain ⟨W, hW⟩ := exists_valuationSubring_over_gaussRing M i0
  set χ := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly
    with hχ
  have hm : χ.Monic := Matrix.charpoly_monic _
  have hroots : ∀ z, (χ.map (EvalTranscendentalInClosure M)).eval z = 0 → z ∈ W := by
    intro z hz
    obtain ⟨σ, hσ⟩ := exists_embedding_eq_of_charpoly_root M x P hX G z hz
    obtain ⟨j, hj⟩ := exists_comap_eq_gaussModel_valuationRing M i0 W hW σ
    rw [← hσ, hj]; exact hV j
  have hcoefW := coeff_mem_of_roots_mem_vieta W _ (hm.map _) hroots
  have hcoefV : ∀ k, aeval M.t (χ.coeff k) ∈ M.V i0 := by
    intro k
    have := hcoefW k
    rw [coeff_map] at this
    rw [← coe_aeval_adjoinedTranscendental M]
    exact (hW _).1 this
  have hO : ∀ k μ, ‖b.j ((χ.coeff k).coeff μ)‖ ≤ 1 := fun k => norm_coeff_le_one_of_aeval_mem M i0 _ (hcoefV k)
  have hCH := cayleyHamilton_evalAtGenerators M x P hX G
  rw [← hχ, eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at hCH
  have hmemk : ∀ k, aeval M.t (χ.coeff k) ∈ M.V i := fun k => aeval_mem_valuationRing_of_norm_coeff_le_one M i _ (hO k)
  have hrelV : (∑ k ∈ Finset.range χ.natDegree, (⟨aeval M.t (χ.coeff k), hmemk k⟩ : M.V i) *
      ⟨EvalAtGenerators M x G, hV i⟩ ^ k + ⟨EvalAtGenerators M x G, hV i⟩ ^ χ.natDegree) = 0 := by
    apply Subtype.ext
    simpa using hCH
  have hrelF := congrArg (M.R i) hrelV
  rw [map_add, map_sum, map_zero] at hrelF
  simp only [map_mul, map_pow] at hrelF
  rw [reduction_eq_residueMap M i (hV i)]
  refine mem_valuationSubring_of_monic_relation₃ Q.1 χ.natDegree (fun k => M.R i ⟨aeval M.t (χ.coeff k), hmemk k⟩)
    (fun k _ => ?_) _ hrelF
  have hl : χ.coeff k ∈ Polynomial.lifts b.O.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro μ
    exact ⟨⟨_, (b.ok.2.2.1 _).2 (hO k μ)⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (mem_lifts _).1 hl
  have : (⟨aeval M.t (χ.coeff k), hmemk k⟩ : M.V i) = PolynomialEvalValuationRing M i q' := by
    apply Subtype.ext; rw [polynomialEvalValuationRing_coe, hq']
  show M.R i _ ∈ Q.1
  rw [this, residueMap_polynomialEvalValuationRing]
  exact aeval_mem_place₅ Q hQ _

end
end PadicSections.G.LocalCurveModels
