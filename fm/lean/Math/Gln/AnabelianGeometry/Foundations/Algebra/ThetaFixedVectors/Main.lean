import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.GroupRingLinearity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

theorem y_pow_mul_mem_of_y_mul_mem (X : FrobeniusLevelData) {n : ℕ} (M : Submodule X.Wk (Fin n → X.A))
    (hy : ∀ m ∈ M, (fun c => X.Dt.y * m c) ∈ M) (j : ℕ) :
    ∀ m ∈ M, (fun c => X.Dt.y ^ j * m c) ∈ M := by
  induction j with
  | zero => intro m hm; simpa using hm
  | succ j ih =>
    intro m hm
    have := hy _ (ih m hm)
    convert this using 1
    funext c; ring

theorem iterate_thetaOperator_mem_of_stable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) {n : ℕ}
    (M : Submodule X.Wk (Fin n → X.A)) (hth : ∀ m ∈ M, (fun c => X.ThetaOperator₂ n0 x0 0 (m c)) ∈ M)
    (N : ℕ) : ∀ m ∈ M, (fun c => (X.ThetaOperator₂ n0 x0 0)^[N] (m c)) ∈ M := by
  induction N with
  | zero => intro m hm; simpa using hm
  | succ N ih =>
    intro m hm
    have := hth _ (ih m hm)
    convert this using 1
    funext c
    rw [Function.iterate_succ_apply']

theorem generationAbsorptionImplication_holds : GenerationAbsorptionImplication := by
  classical
  intro hgen habs X hX hD n0 x0 hG n hn E' hE'fix hE'st
  have hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c :=
    hX.2.2.2.2.2.2.2.2.1
  have hi0 : x0 X.ist < X.q ^ n0 - 1 := hG.2.2.2.2.2
  have hMy := coordinate_mul_mem_thetaZeroImage X n0 x0 hX hW E' hG
  have hMth := thetaOperator_mem_thetaZeroImageSubmodule X n0 x0 hX hW E'
  have hgen' := hgen X hX hD n0 x0 hG n hn (ThetaZeroImageSubmodule X n0 x0 hW E') hMy hMth
  obtain ⟨La, hLa⟩ := habs X hX n0 x0 hG
  refine ⟨{i | ∀ a, ∃ D' : Polynomial X.Wk, X.NzP D' ∧
    (fun c => X.EvalAtCoordinate D' * X.galoisSumAction i a c) ∈ ThetaZeroImageSubmodule X n0 x0 hW E'}, ?_, ?_⟩
  · intro i hi et het
    choose Df hDf using hi
    have hDn : X.NzP (∏ l ∈ La, Df l) := nzP_finset_prod X La Df (fun l _ => (hDf l).1)
    have hDl : ∀ l ∈ La, (fun c => X.EvalAtCoordinate (∏ l ∈ La, Df l) * X.galoisSumAction i l c) ∈
        ThetaZeroImageSubmodule X n0 x0 hW E' := by
      intro l hl
      rw [← Finset.mul_prod_erase La Df hl, Dy_mul_eq_mul_Dy]
      have := evalAtCoordinate_mul_mem_of_coordinate_mul_mem X _ hMy (∏ l' ∈ La.erase l, Df l') _ (hDf l).2
      convert this using 1
      funext c; ring
    have hmem := hLa _ hDn het
    have hM : X.galoisSumAction i et ∈ ThetaZeroImageSubmodule X n0 x0 hW E' := by
      have hspan : Submodule.span X.Wk {z | ∃ (N j : ℕ) (l : X.A), l ∈ La ∧
          z = (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate (∏ l ∈ La, Df l) * X.Dt.y ^ j * l)} ≤
          (ThetaZeroImageSubmodule X n0 x0 hW E').comap (GaloisSumActionLinear X hX i) := by
        rw [Submodule.span_le]
        rintro z ⟨N, j, l, hl, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        show X.galoisSumAction i ((X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate (∏ l ∈ La, Df l) * X.Dt.y ^ j * l)) ∈ _
        rw [galoisSumAction_iterate_thetaOperator X n0 x0 hX hG,
          galoisSumAction_invariant_mul₂ X hX i _ (fun de => act_Dy_mul_y_pow X hX de _ j)]
        apply iterate_thetaOperator_mem_of_stable X n0 x0 _ hMth N
        have := y_pow_mul_mem_of_y_mul_mem X _ hMy j _ (hDl l hl)
        convert this using 1
        funext c; ring
      exact hspan hmem
    apply mem_of_mem_generated_of_thetaFixed X n0 x0 hX hW hi0 E' hE'st _ (thetaZeroImageSubmodule_le_thetaWordSpan X n0 x0 hX hW E' hM)
    intro c
    show X.ThetaOperator₂ n0 x0 (x0 X.ist) (X.galoisSumAction i et c) = X.galoisSumAction i et c
    have h1 := congrFun (galoisSumAction_thetaOperator X n0 x0 hX hG i (x0 X.ist) et) c
    rw [← h1]
    have h2 : X.ThetaOperator₂ n0 x0 (x0 X.ist) et = et := het.1
    rw [h2]
  · intro m hm
    exact hgen' m (mem_thetaZeroImageSubmodule_of_fixed X n0 x0 hX hW E' hE'fix m hm)

end FrobeniusLevelData
end Hzk
end G
end PadicSections
