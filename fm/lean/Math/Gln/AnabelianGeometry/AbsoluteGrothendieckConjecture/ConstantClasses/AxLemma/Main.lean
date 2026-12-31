import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AxLemma.ConjugatesOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Main

namespace AbsoluteGrothendieck.ConstantClassPlane.AxLemma₂
open Polynomial AbsoluteGrothendieck.ConstantClassPlane
noncomputable section

theorem ax_lemma_isometry_group : Axg_Cut := by
  intro p K Γ _ _ _ _ _ _ _ hp hpK hiso hd x ε hx
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hx 1)
  rcases hε0.eq_or_lt with h0 | hε
  · refine ⟨x, fun σ => ?_, by simp [← h0]⟩
    have h := hx σ
    rw [← h0] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let F : Subfield K := FixedPoints.subfield Γ K
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨⟨(p : K)⁻¹, inv_mem (natCast_mem _ p)⟩, by
        show 1 < ‖(p : K)⁻¹‖
        rw [norm_inv, hpK, inv_inv]
        exact hp1⟩ }
  have hFc : IsClosed (F : Set K) := by
    have he : (F : Set K) = ⋂ σ : Γ, {x | σ • x = x} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
      rfl
    rw [he]
    refine isClosed_iInter fun σ => isClosed_eq ?_ continuous_id
    exact (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom Γ K σ) (hiso σ)).continuous
  haveI : CompleteSpace F := hFc.completeSpace_coe
  have hpF : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    show ‖((p : F) : K)‖ = _
    push_cast
    exact hpK
  obtain ⟨y, hyalg, hy⟩ := hd x ε hε
  have hyi : IsIntegral F y := hyalg.isIntegral
  set L : IntermediateField F K := IntermediateField.adjoin F ((minpoly F y).rootSet K) with hL
  haveI hspl : (minpoly F y).IsSplittingField F L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional F L := Polynomial.IsSplittingField.finiteDimensional L (minpoly F y)
  haveI : Normal F L := Normal.of_isSplittingField (minpoly F y)
  have hyL : y ∈ L := IntermediateField.subset_adjoin _ _ (by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hyi, minpoly.aeval _ _⟩)
  letI : NormedAlgebra F L :=
    { (inferInstance : Algebra F L) with
      norm_smul_le := fun c z => by
        show ‖((c • z : L) : K)‖ ≤ ‖((c : F) : K)‖ * ‖(z : K)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]
        rfl }
  obtain ⟨z, hz⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axLemmaFiniteNormal_normed (F := F) (E := L) hp hpF ⟨y, hyL⟩ ε (by
    intro e
    have hr : aeval ((e ⟨y, hyL⟩ : L) : K) (minpoly F y) = 0 := by
      have h1 : aeval (⟨y, hyL⟩ : L) (minpoly F y) = 0 := by
        apply L.val.injective
        have h := aeval_algHom_apply L.val (⟨y, hyL⟩ : L) (minpoly F y)
        exact h.symm.trans ((minpoly.aeval F y).trans (map_zero _).symm)
      have h2 := aeval_algHom_apply (L.val.comp (e : L →ₐ[F] L)) (⟨y, hyL⟩ : L) (minpoly F y)
      rw [h1, map_zero] at h2
      exact h2
    obtain ⟨τ, hτ⟩ := exists_smul_eq_of_root_minpoly hyalg _ hr
    show ‖((e ⟨y, hyL⟩ : L) : K) - y‖ ≤ ε
    rw [← hτ]
    have h3 : τ • y - y = τ • (y - x) + ((τ • x - x) + (x - y)) := by rw [smul_sub]; ring
    rw [h3]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx τ) hy.le)))
    rw [hiso, norm_sub_rev]
    exact hy.le)
  have hz' : ‖y - (z : K)‖ ≤ (p : ℝ) ^ 2 * ε := hz
  refine ⟨z, z.2, ?_⟩
  have h4 : x - (z : K) = (x - y) + (y - z) := by ring
  rw [h4]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy.le.trans ?_) (hz'.trans ?_))
  · exact le_mul_of_one_le_left hε0 (one_le_pow₀ hp1.le)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le (by norm_num)) hε0

end
end AbsoluteGrothendieck.ConstantClassPlane.AxLemma₂
