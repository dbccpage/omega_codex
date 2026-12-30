import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanCoordinate
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section

namespace ArtinGaloisProofs.ArchimedeanLieRegularity
open ArtinGaloisProofs.ThetaRegularity ArtinGalois.SliceCentralCharacter ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem archComponent_mul_exp (a : LieAlgebraBasisIndex k N) (y : RamanujanSelberg.G k N) (t : ℝ) (w : InfinitePlace k) :
    cI w (y * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • LieAlgebraBasisIndex.X a)).unit) =
      cI w y * (if a.1 = w then NormedSpace.exp ((t : ℂ) • LieAlgebraBasisIndex.X a) else 1) := by
  rw [archComponent_map_mul, archComponent_archInclusion]
  split_ifs
  · rfl
  · rfl

theorem der_fact (x : ℂ) (D : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ) (m : List (LieAlgebraBasisIndex k N)) :
    der m (fun y : RamanujanSelberg.G k N => x * ∏ w, D w (cI w y)) = fun y => x * ∏ w, wordDerivAt m w (D w) (cI w y) := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) (LieAlgebraBasisIndex.X a) (der m _) = _
    rw [ih]
    funext y
    show deriv (fun t : ℝ => x * ∏ w, wordDerivAt m w (D w)
        (cI w (y * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • LieAlgebraBasisIndex.X a)).unit))) 0 =
      x * ∏ w, (if a.1 = w then rightLieDeriv (LieAlgebraBasisIndex.X a) (wordDerivAt m w (D w)) else wordDerivAt m w (D w)) (cI w y)
    simp only [archComponent_mul_exp]
    have e : (fun t : ℝ => x * ∏ w, wordDerivAt m w (D w)
        (cI w y * if a.1 = w then NormedSpace.exp ((t : ℂ) • LieAlgebraBasisIndex.X a) else 1)) =
        fun t : ℝ => x * (wordDerivAt m a.1 (D a.1) (cI a.1 y * NormedSpace.exp ((t : ℂ) • LieAlgebraBasisIndex.X a)) *
          ∏ w ∈ Finset.univ.erase a.1, wordDerivAt m w (D w) (cI w y)) := by
      funext t
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1), if_pos rfl]
      congr 2
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hw)), mul_one]
    have e2 : ∏ w, (if a.1 = w then rightLieDeriv (LieAlgebraBasisIndex.X a) (wordDerivAt m w (D w)) else wordDerivAt m w (D w)) (cI w y) =
        rightLieDeriv (LieAlgebraBasisIndex.X a) (wordDerivAt m a.1 (D a.1)) (cI a.1 y) * ∏ w ∈ Finset.univ.erase a.1, wordDerivAt m w (D w) (cI w y) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1), if_pos rfl]
      refine congrArg _ (Finset.prod_congr rfl fun w hw => ?_)
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hw))]
    rw [e, deriv_const_mul_field', deriv_mul_const_field', e2]
    rfl

theorem hc0_of (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (x : RamanujanSelberg.Ad k)
    (hx : x.2 = 0) : (c x).2 = 0 := by
  obtain ⟨-, hn⟩ := hstd k c hc
  refine RestrictedProduct.ext _ _ fun v => ?_
  have := hn x v
  rw [hx] at this
  exact norm_eq_zero.1 (this.trans (norm_eq_zero.2 rfl))

theorem archComponent_bar_eq_map_star (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : InfinitePlace k) (y : RamanujanSelberg.G k N) :
    cI w (g.bar y) = (cI w y).map star := by
  ext i j
  exact c_inf g.c g.hc.1 g.hc.2 (hc0_of hstd g.c g.hc) w _

theorem main (hstd : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (κ : ℕ)
    (l : (k →+* ℂ) → Multiset ℤ) (Φa : RamanujanSelberg.G k N → ℂ) (hA : Arch l κ Φa) (m : List (LieAlgebraBasisIndex k N)) :
    ∃ C : ℝ, ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s →
    Continuous (der m fun y => Φa (g.act s y)) ∧
    (∀ (a : LieAlgebraBasisIndex k N) (y : RamanujanSelberg.G k N), DifferentiableAt ℝ
      (fun t : ℝ => der m (fun y => Φa (g.act s y)) (y * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0) ∧
    ‖der m (fun y => Φa (g.act s y)) 1‖ ≤ C * ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s) ^ (-(κ : ℝ)) := by
  obtain ⟨x, Φ, v, hΦa, hw⟩ := hA
  have hK : ∀ w : InfinitePlace k, ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Matrix (Fin N) (Fin N) ℂ, S * S.map star = 1 →
      ContDiffOn ℝ ∞ (iteratedRightLieDeriv (wordLettersAt m w) (fun B => Φ w (B⁻¹ * S * B.map star))) (invertibleMatrices₂ N) ∧
      ‖iteratedRightLieDeriv (wordLettersAt m w) (fun B => Φ w (B⁻¹ * S * B.map star)) 1‖ ≤ K * ArtinGalois.KA.entrywiseNorm S ^ (-(κ : ℝ)) := by
    intro w
    obtain ⟨-, -, hv, ⟨μ, hμ, -, hΦ⟩, hbd⟩ := hw w
    exact place_bound (Φ w) (v w) hv μ hΦ κ hbd (wordLettersAt m w)
  choose K hK0 hK using hK
  refine ⟨‖x‖ * ∏ w, K w, fun s hs => ?_⟩
  have hs' : s * g.bar s = 1 := hs
  have hS : ∀ w, cI w s * (cI w s).map star = 1 := fun w => by
    rw [← archComponent_bar_eq_map_star hstd g, ← archComponent_map_mul, hs', archComponent_map_one]
  let D : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ := fun w B => Φ w (B⁻¹ * cI w s * B.map star)
  have hF : (fun y => Φa (g.act s y)) = fun y => x * ∏ w, D w (cI w y) := by
    funext y
    rw [hΦa]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    show Φ w (cI w (y⁻¹ * s * g.bar y)) = _
    rw [archComponent_map_mul, archComponent_map_mul, archComponent_map_inv, archComponent_bar_eq_map_star hstd g]
  have hD : ∀ w, ContDiffOn ℝ ∞ (wordDerivAt m w (D w)) (invertibleMatrices₂ N) := fun w => by
    rw [wordDerivAt_eq]; exact (hK w _ (hS w)).1
  rw [hF, der_fact x D m]
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_const.mul (continuous_finsetProd _ fun w _ =>
      (hD w).continuousOn.comp_continuous (continuous_archComponent₂ w) fun y => archComponent_mem_invertibleMatrices w y)
  · intro a y
    simp only [archComponent_mul_exp]
    refine (differentiableAt_const x).mul (DifferentiableAt.fun_finsetProd fun w _ => ?_)
    by_cases h : a.1 = w
    · simp only [h, if_true]
      have h0 : cI w y * NormedSpace.exp (((0 : ℝ) : ℂ) • LieAlgebraBasisIndex.X a) = cI w y := by rw [exp_zero', mul_one]
      have hg : DifferentiableAt ℝ (wordDerivAt m w (D w)) (cI w y * NormedSpace.exp (((0 : ℝ) : ℂ) • LieAlgebraBasisIndex.X a)) := by
        rw [h0]
        exact ((hD w).differentiableOn (by simp)).differentiableAt (isOpen_invertibleMatrices.mem_nhds (archComponent_mem_invertibleMatrices w y))
      exact hg.comp (0 : ℝ) (path_deriv (cI w y) (LieAlgebraBasisIndex.X a)).differentiableAt
    · simp only [h, if_false, mul_one]
      exact differentiableAt_const _
  · show ‖x * ∏ w, wordDerivAt m w (D w) (cI w 1)‖ ≤ _
    simp only [archComponent_map_one, wordDerivAt_eq]
    calc ‖x * ∏ w, iteratedRightLieDeriv (wordLettersAt m w) (D w) 1‖ = ‖x‖ * ∏ w, ‖iteratedRightLieDeriv (wordLettersAt m w) (D w) 1‖ := by
          rw [norm_mul, norm_prod]
      _ ≤ ‖x‖ * ∏ w, (K w * ArtinGalois.KA.entrywiseNorm (cI w s) ^ (-(κ : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun w _ => (hK w _ (hS w)).2) (norm_nonneg _)
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
end ArtinGaloisProofs.ArchimedeanLieRegularity
