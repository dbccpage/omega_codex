import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeDefs
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylCharacterFormula.StableSubspaces
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ExteriorAlgebraWeights
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section

namespace ArtinAllFieldsLemmas.InfinitesimalIrreducibility
open UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc ArtinAllFieldsProofs.P3_11.KosD

variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}

theorem gE_nhds (k l : Fin n) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ent (gE k l s) = fun a b => (1 + s • Matrix.single k l (1 : ℂ)) a b := by
  have c : Continuous fun s : ℂ => (1 + s • Matrix.single k l (1 : ℂ)).det := by fun_prop
  have hd : ∀ᶠ s in 𝓝 (0 : ℂ), (1 + s • Matrix.single k l (1 : ℂ)).det ≠ 0 :=
    (c.tendsto 0).eventually_ne (by simp)
  filter_upwards [hd] with s hs
  funext a b
  simp only [ent, gE, dif_pos (isUnit_iff_ne_zero.2 hs)]
  rfl

theorem dEm_eq (h : Alg ξ) (k l : Fin n) :
    derivElementaryMatrix ξ k l = dX ξ (Matrix.single k l (1 : ℂ)) := by
  obtain ⟨R, r1, r2⟩ := h.R
  have op : InvertibleMatrixSet ℂ (Fin n) ∈ 𝓝 (ent (1 : GL (Fin n) ℂ)) := isOpen_invertibleMatrixSet.mem_nhds (ent_mem 1)
  ext i j
  have df : HasFDerivAt (R i j) (fderiv ℂ (R i j) (ent 1)) (ent 1) :=
    (((r1 i j).contDiffAt op).differentiableAt (by simp)).hasFDerivAt
  have ev : dX ξ (Matrix.single k l (1 : ℂ)) i j =
      fderiv ℂ (R i j) (ent 1) fun a b => Matrix.single k l (1 : ℂ) a b := by
    have c := (df.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ent_deriv 1 (Matrix.single k l (1 : ℂ))) (by simp [expG_zero])
    refine (h.has _ i j).unique
      (c.congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_)
    · simp only [Function.comp, r2]
    · simp
  have hp : HasDerivAt (fun s : ℂ => fun a b => (1 + s • Matrix.single k l (1 : ℂ)) a b)
      (fun a b => Matrix.single k l (1 : ℂ) a b) 0 := by
    refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using
      ((hasDerivAt_id (0 : ℂ)).mul_const (Matrix.single k l (1 : ℂ) a b)).const_add
        ((1 : Matrix (Fin n) (Fin n) ℂ) a b)
  have c := df.comp_hasDerivAt_of_eq (0 : ℂ) hp (by funext a b; simp [ent])
  rw [ev, derivElementaryMatrix, Matrix.of_apply]
  refine (c.congr_of_eventuallyEq ?_).deriv
  filter_upwards [gE_nhds k l] with s hs
  simp only [Function.comp, r2, hs]

theorem derivative_mulVec_mem_of_stable (h : Alg ξ) (U : Submodule ℂ (Fin d → ℂ))
    (hU : ∀ a b, ∀ u ∈ U, derivElementaryMatrix ξ a b *ᵥ u ∈ U) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∀ u ∈ U, dX ξ X *ᵥ u ∈ U := by
  intro u hu
  obtain ⟨L, hL⟩ := h.lin
  rw [← hL, UnitaryBaseChange.ExteriorWeightCohomology.L_sum]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  refine U.sum_mem fun a _ => U.sum_mem fun b _ => U.smul_mem _ ?_
  rw [hL, ← dEm_eq h]
  exact hU a b u hu

theorem diag_mem (h : Alg ξ) (U : Submodule ℂ (Fin d → ℂ))
    (hU : ∀ a b, ∀ u ∈ U, derivElementaryMatrix ξ a b *ᵥ u ∈ U)
    (g : GL (Fin n) ℂ) (y : Fin n → ℂ) (hg : g.val = diagonal y) :
    ∀ u ∈ U, ξ g *ᵥ u ∈ U := by
  intro u hu
  have hy : ∀ i, y i ≠ 0 := fun i z => g.det_ne_zero (by
    rw [hg, det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) z)
  have ge : g = matrixExpGL (diagonal fun i => Complex.log (y i)) 1 := Units.ext (by
    rw [expG_val, RCLike.ofReal_one, one_smul, Matrix.exp_diagonal, hg]
    congr 1; funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_log (hy i)])
  rw [ge, UnitaryTraceFormula.WeylCharacterFormula₂.xi_exp h, expG_val]
  refine UnitaryTraceFormula.WeylCharacterFormula₂.exp_stab U (fun w hw => ?_) hu
  simpa using derivative_mulVec_mem_of_stable h U hU _ w hw

end ArtinAllFieldsLemmas.InfinitesimalIrreducibility

namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsLemmas.InfinitesimalIrreducibility

theorem derivativeIrreducible_holds : ArtinAllFieldsProofs.P3_11.DerivativeIrreducible := by
  unfold ArtinAllFieldsProofs.P3_11.DerivativeIrreducible
  intro n d ξ lam hw U hU
  obtain ⟨halg, hirr, _⟩ := hw
  have hU' : ∀ a b, ∀ u ∈ U, KosD.derivElementaryMatrix ξ a b *ᵥ u ∈ U := fun a b u hu => by
    simpa [KosD.dE, Matrix.toLin'_apply] using hU a b u hu
  refine hirr.2 U fun g => ?_
  refine UnitaryTraceFormula.WeylCharacterFormula₂.stab halg U (fun a b u hu => ?_) (diag_mem halg U hU') g
  simpa [UnitaryBaseChange.Wt.MatrixUnitDerivativeMatrix] using derivative_mulVec_mem_of_stable halg U hU' (Matrix.single a b 1) u hu

end ArtinAllFieldsProofs.P3_11
