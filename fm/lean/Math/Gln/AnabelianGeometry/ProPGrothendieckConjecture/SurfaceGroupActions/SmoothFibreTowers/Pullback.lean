import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.NormalisedFormsDefs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
theorem isHomogeneous_two_mul_of_bihomogeneous {D J : Type} [Field D] {n : ℕ} {F : MvPolynomial (J ⊕ J) D} (b : NodalCurveReduction.IsSymmetricBihomogeneous n F) : F.IsHomogeneous (2 * n) := fun d hd => by
  have := congrArg (fun z : ℕ × ℕ => z.1 + z.2) (b.2.1 hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib] at this ⊢
  rw [two_mul, ← this]
  exact Finset.sum_congr rfl fun i _ => by cases i <;> simp
theorem eq_of_eval_pair_eq {D J : Type} [Field D] [Infinite D] {F F' : MvPolynomial (J ⊕ J) D} (e : ∀ a b, NodalCurveReduction.e2 F a b = NodalCurveReduction.e2 F' a b) : F = F' :=
  MvPolynomial.funext fun u => by have := e (u ∘ .inl) (u ∘ .inr); rwa [NodalCurveReduction.e2, NodalCurveReduction.e2, Sum.elim_comp_inl_inr] at this
def pullbackAlongMatrix {D I J : Type} [Field D] [Fintype J] (A : Matrix I J D) (F : MvPolynomial (I ⊕ I) D) : MvPolynomial (J ⊕ J) D :=
  aeval (Sum.elim (fun i => ∑ j, A i j • X (.inl j)) fun i => ∑ j, A i j • X (.inr j)) F
theorem eval_pair_pullbackAlongMatrix {D I J : Type} [Field D] [Fintype J] (A : Matrix I J D) (F : MvPolynomial (I ⊕ I) D) (a b) : NodalCurveReduction.e2 (pullbackAlongMatrix A F) a b = NodalCurveReduction.e2 F (A *ᵥ a) (A *ᵥ b) := by
  rw [NodalCurveReduction.e2, NodalCurveReduction.e2, pullbackAlongMatrix, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  show (aeval _).comp (aeval _) F = aeval _ F
  congr 1
  ext i
  cases i <;> simp [Matrix.mulVec, dotProduct]
theorem isHomogeneous_pullbackAlongMatrix {D I J : Type} [Field D] [Fintype J] (A : Matrix I J D) {F : MvPolynomial (I ⊕ I) D} {n} (h : F.IsHomogeneous n) : (pullbackAlongMatrix A F).IsHomogeneous n := by
  have := h.aeval (n := 1) (Sum.elim (fun i => ∑ j, A i j • X (.inl j)) fun i => ∑ j, A i j • (X (.inr j) : MvPolynomial (J ⊕ J) D)) fun i => by
    cases i <;> exact Submodule.sum_mem (homogeneousSubmodule _ D 1) fun j _ => Submodule.smul_mem _ _ (isHomogeneous_X _ _)
  rwa [one_mul] at this
theorem eval_pair_smul {D J : Type} [Field D] (c : D) (F : MvPolynomial (J ⊕ J) D) (a b) : NodalCurveReduction.e2 (c • F) a b = c * NodalCurveReduction.e2 F a b := by simp [NodalCurveReduction.e2, smul_eq_C_mul]
theorem normalisedPullbacksExist_holds : NormalisedPullbacksExist := by
  intro p _ h n F A b s
  have hh := (isHomogeneous_two_mul_of_bihomogeneous b).map (algebraMap _ ℂ_[p])
  have n0 : pullbackAlongMatrix A (map (algebraMap _ ℂ_[p]) F) ≠ 0 := fun z => b.1 <| map_injective _ (algebraMap _ ℂ_[p]).injective <| eq_of_eval_pair_eq fun u v => by
    obtain ⟨u, rfl⟩ := s u
    obtain ⟨v, rfl⟩ := s v
    rw [← eval_pair_pullbackAlongMatrix, z, map_zero]; simp [NodalCurveReduction.e2]
  refine ⟨isHomogeneous_two_mul_of_bihomogeneous b, ?_, fun F' ⟨_, ⟨e, he⟩, c, hc⟩ => ?_⟩
  · obtain ⟨e, he, m⟩ := Finset.exists_max_image _ (fun e => ‖(pullbackAlongMatrix A (map (algebraMap _ ℂ_[p]) F)).coeff e‖) (support_nonempty.2 n0)
    have e0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he
    refine ⟨(coeff e (pullbackAlongMatrix A (map (algebraMap _ ℂ_[p]) F)))⁻¹ • pullbackAlongMatrix A (map (algebraMap _ ℂ_[p]) F), fun d => ?_, ⟨e, by simp [e0]⟩, _, fun u v => by rw [eval_pair_smul, eval_pair_pullbackAlongMatrix]⟩
    rw [CompatibilityTheory.MvPolynomial.coeff_smul, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 e0), mul_one]
    by_cases k : d ∈ (pullbackAlongMatrix A (map (algebraMap _ ℂ_[p]) F)).support
    · exact m d k
    · simp [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 k]
  · have q : F' = c • pullbackAlongMatrix A (map (algebraMap _ ℂ_[p]) F) := eq_of_eval_pair_eq fun u v => by rw [eval_pair_smul, eval_pair_pullbackAlongMatrix, hc]
    refine ⟨q ▸ Submodule.smul_mem (homogeneousSubmodule _ _ _) _ (isHomogeneous_pullbackAlongMatrix A hh), c, fun z => ?_, hc⟩
    simp [q, z] at he
end ProPGrothendieck.SurfaceActionLimitTower.J
