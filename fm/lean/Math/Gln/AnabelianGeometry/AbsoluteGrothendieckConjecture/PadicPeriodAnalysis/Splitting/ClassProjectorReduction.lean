import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SummandBounds

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem finset_sum_matrix_mulVec {n : ℕ} {κ : Type*} (s : Finset κ)
    (M : κ → Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C'))
    (v : Fin n → MvPowerSeries (Fin g) C') :
    (∑ i ∈ s, M i).mulVec v = ∑ i ∈ s, (M i).mulVec v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem class_reduce [CompleteSpace C'] (B : polydiscConnectionBundle p C' g act d) (hp : 0 < p)
    {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → C'}
    {E : ι → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')}
    (hdata : isPieceDecompositionData B ι X E) {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p)
    (hd : derivationBoundAtRadius d r) (lam : C') (hlam : (p : ℝ) < ‖lam‖) (S : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Polynomial C') (M : ℝ), 0 ≤ M →
      (∀ i, AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm (X i) ‖lam‖ ((if i ∈ S then 1 else 0) - P) ≤ M) →
      ∀ w ∈ idempotentBundleSections (B.e r) r,
        vectorGaussNorm r ((∑ i ∈ S, E i r).mulVec w - polynomialOperatorApplyVector P B.na w) ≤
          C * M * vectorGaussNorm r w := by
  classical
  have hpc : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Polynomial C') (W : bundleSectionSpace B hr),
      ‖(Polynomial.aeval (connectionContinuousLinearMap B hr hrad hd) P)
        (matrixSectionOperator B hr (E i r) (hdata.1 r hrad i).1 (hdata.1 r hrad i).2.2.1 W)‖ ≤
        C * AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm (X i) ‖lam‖ P * ‖W‖ := fun i =>
    norm_aeval_apply_le_discGaussNorm_mul B hp hr hrad hd (X i) (E i r) (hdata.1 r hrad i).1
      (hdata.1 r hrad i).2.2.1 (hdata.1 r hrad i).2.1 (hdata.1 r hrad i).2.2.2.2.2.1 lam hlam
  choose Ci hCi0 hCi using hpc
  refine ⟨∑ i, Ci i, Finset.sum_nonneg fun i _ => hCi0 i, fun P M hM hPM w hw => ?_⟩
  set W : bundleSectionSpace B hr := normedSections.mk hr w hw with hWdef
  set EL : ι → (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) := fun i =>
    matrixSectionOperator B hr (E i r) (hdata.1 r hrad i).1 (hdata.1 r hrad i).2.2.1 with hELdef
  set A := connectionContinuousLinearMap B hr hrad hd with hA
  have hELv : ∀ i, (EL i W).vec = (E i r).mulVec w := fun i => rfl
  have hsumW : ∑ i, EL i W = W := by
    apply normedSections.ext
    show (∑ i, EL i W).vec = w
    rw [normedSections.vec_sum]
    simp only [hELv]
    rw [← finset_sum_matrix_mulVec, hdata.2.2 r hrad, hw.2]
  have hterm : ∀ i, (Polynomial.aeval A ((if i ∈ S then 1 else 0) - P)) (EL i W) =
      (if i ∈ S then EL i W else 0) - (Polynomial.aeval A P) (EL i W) := by
    intro i
    rw [map_sub, ContinuousLinearMap.sub_apply]
    split_ifs
    · rw [map_one, ContinuousLinearMap.one_apply]
    · rw [map_zero, ContinuousLinearMap.zero_apply]
  have hkey : (∑ i ∈ S, E i r).mulVec w - polynomialOperatorApplyVector P B.na w =
      (∑ i, (Polynomial.aeval A ((if i ∈ S then 1 else 0) - P)) (EL i W)).vec := by
    have h1 : polynomialOperatorApplyVector P B.na w = ((Polynomial.aeval A P) W).vec :=
      (vec_aeval_eq_polynomialOperatorApply B hr hrad hd P W).symm
    simp only [hterm]
    rw [Finset.sum_sub_distrib, ← map_sum, hsumW, normedSections.vec_sub, ← h1, normedSections.vec_sum,
      finset_sum_matrix_mulVec]
    congr 1
    have hv : ∀ i, (if i ∈ S then EL i W else 0).vec = if i ∈ S then (E i r).mulVec w else 0 :=
      fun i => by split_ifs <;> rfl
    simp only [hv]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hkey, ← normedSections.norm_def]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hCi0 i) hM) (vectorGaussNorm_nonneg₄ r w))
    fun i _ => ?_
  refine (hCi i _ W).trans ?_
  have hWn : ‖W‖ = vectorGaussNorm r w := rfl
  rw [hWn]
  have hCle : Ci i ≤ ∑ j, Ci j := Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
  have hw0 := vectorGaussNorm_nonneg₄ r w
  calc Ci i * AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm (X i) ‖lam‖ ((if i ∈ S then 1 else 0) - P) * vectorGaussNorm r w
      ≤ Ci i * M * vectorGaussNorm r w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPM i) (hCi0 i)) hw0
    _ ≤ (∑ j, Ci j) * M * vectorGaussNorm r w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hM) hw0

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
