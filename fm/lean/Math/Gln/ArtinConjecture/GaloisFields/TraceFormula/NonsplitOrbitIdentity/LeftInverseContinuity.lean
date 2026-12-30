import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.LeftInverse
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.Continuity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.CoordinateBounds
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.IteratedOrbitIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt)
open ArtinGaloisProofs.InertOrbitalIntegrability (OrbitalSectionLowerLeftBlock OrbitalSectionLowerRightBlock OrbitalUnipotentUpperRightBlock orbitalSectionLowerLeftBlock_apply orbitalSectionLowerRightBlock_apply orbitalUnipotentUpperRightBlock_apply sub_u u_det barM_orbitalSectionLowerLeftBlock bar_blocks bar_one' bar_zero' blockTriangular_orbitalSectionLowerRightBlock orbitalSectionLowerRightBlock_apply_self det_orbitalSectionLowerRightBlock)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

open ArtinGaloisProofs.InertUnramifiedVector (cont_cAt)

section cont
variable {A : Type} [TopologicalSpace A] {m : ℕ}

theorem cPm (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : Q.x.K) (f : A → Matrix (Fin m) (Fin r) Q.x.K)
    (hf : Continuous f) : Continuous fun a => InverseCornerFromBlock a0 off hm δ (f a) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [InverseCornerFromBlock, of_apply]
  split_ifs
  · exact continuous_const
  · exact (hf.matrix_elem _ _).div_const _
  · exact continuous_const

theorem cQf (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : Q.x.K) (f : A → Matrix (Fin r) (Fin r) Q.x.K)
    (hf : Continuous f) : Continuous fun a => RecoveryNumerator a0 off hm δ (f a) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [RecoveryNumerator, of_apply]
  split_ifs
  · exact ((continuous_const.sub hf).matrix_elem _ _).div_const _
  · exact continuous_const

theorem cZr (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : Q.x.K) (f : A → Matrix (Fin r) (Fin r) Q.x.K)
    (hf : Continuous f) (g : A → Matrix (Fin m) (Fin r) Q.x.K) (hg : Continuous g) :
    Continuous fun a => RecoveredUpperBlock a0 off hm δ (f a) (g a) :=
  (cQf Q a0 off hm δ f hf).matrix_mul (cPm Q a0 off hm δ g hg).matrix_adjugate

theorem cCm (a0 : ℕ) (f : A → Matrix (Fin m) (Fin m) Q.x.K) (hf : Continuous f) :
    Continuous fun a => ConjugateTraceCorrection Q.σ a0 (f a) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [ConjugateTraceCorrection, of_apply]
  split_ifs
  · exact ((Q.cont.comp (hf.matrix_elem _ _)).add (hf.matrix_elem _ _)).sub continuous_const
  · exact continuous_const

theorem cYr (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : Q.x.K) (f : A → Matrix (Fin r) (Fin r) Q.x.K)
    (hf : Continuous f) (g : A → Matrix (Fin m) (Fin r) Q.x.K) (hg : Continuous g)
    (e : A → Matrix (Fin m) (Fin m) Q.x.K) (he : Continuous e) :
    Continuous fun a => RecoveredUnitriangular Q.σ a0 off hm δ (f a) (g a) (e a) := by
  have c0 : Continuous fun a => (RecoveredUpperBlock a0 off hm δ (f a) (g a)).map Q.σ :=
    (ArtinGaloisProofs.InertOrbitalIntegrability.jj.cont_bar Q).comp (cZr Q a0 off hm δ f hf g hg)
  have c3 : Continuous fun a => HMul.hMul (g a) ((RecoveredUpperBlock a0 off hm δ (f a) (g a)).map Q.σ) := hg.matrix_mul c0
  have c5 : Continuous fun a => e a - HMul.hMul (g a) ((RecoveredUpperBlock a0 off hm δ (f a) (g a)).map Q.σ) +
      (1 : Matrix (Fin m) (Fin m) Q.x.K) := (he.sub c3).add continuous_const
  have c6 : Continuous fun a => (2:Q.x.K)⁻¹ • (e a - HMul.hMul (g a) ((RecoveredUpperBlock a0 off hm δ (f a) (g a)).map Q.σ) +
      (1 : Matrix (Fin m) (Fin m) Q.x.K)) := c5.const_smul ((2:Q.x.K)⁻¹)
  have c4 : Continuous fun a => ((2:Q.x.K)⁻¹ • (e a - HMul.hMul (g a) ((RecoveredUpperBlock a0 off hm δ (f a) (g a)).map Q.σ) +
      (1 : Matrix (Fin m) (Fin m) Q.x.K))).adjugate := c6.matrix_adjugate
  have c7 : Continuous fun a => ConjugateTraceCorrection Q.σ a0 (InverseCornerFromBlock a0 off hm δ (g a)).adjugate :=
    cCm Q a0 _ (cPm Q a0 off hm δ g hg).matrix_adjugate
  have c8 : Continuous fun a => (2:Q.x.K)⁻¹ • ConjugateTraceCorrection Q.σ a0 (InverseCornerFromBlock a0 off hm δ (g a)).adjugate :=
    c7.const_smul ((2:Q.x.K)⁻¹)
  have c1 : Continuous fun a => (1 : Matrix (Fin m) (Fin m) Q.x.K) +
      (2:Q.x.K)⁻¹ • ConjugateTraceCorrection Q.σ a0 (InverseCornerFromBlock a0 off hm δ (g a)).adjugate := continuous_const.add c8
  exact c1.matrix_mul c4

end cont

theorem continuous_recovery (h : r ≤ n) (hm : n - r = (n - 2 * r) + r ∧ 0 < r) (L : ℕ) (hjr : r < j) (hjn : j < n)
    (hL : L ≤ r) : Continuous (rec Q h hm L hjr hjn hL) := by
  have cT : Continuous (Tq Q h) := continuous_id.matrix_submatrix _ _
  have c11 : Continuous fun T => (Tq Q h T).toBlocks₁₁ :=
    continuous_pi fun a => continuous_pi fun c => cT.matrix_elem (Sum.inl a) (Sum.inl c)
  have c21 : Continuous fun T => (Tq Q h T).toBlocks₂₁ :=
    continuous_pi fun a => continuous_pi fun c => cT.matrix_elem (Sum.inr a) (Sum.inl c)
  have c22 : Continuous fun T => (Tq Q h T).toBlocks₂₂ :=
    continuous_pi fun a => continuous_pi fun c => cT.matrix_elem (Sum.inr a) (Sum.inr c)
  have cY : Continuous (LeftInverseLowerRightBlock Q h hm j) := cYr Q _ _ hm _ _ c11 _ c21 _ c22
  have cZ : Continuous (LeftInverseUpperRightBlock Q h hm j) := cZr Q _ _ hm _ _ c11 _ c21
  have cX : Continuous (LeftInverseLowerLeftProduct Q h hm j) := cY.matrix_mul c21
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)))
  · exact continuous_pi fun c => cont_cAt Q _ (cX.matrix_elem _ _)
  · exact continuous_pi fun p => cont_cAt Q _ (cX.matrix_elem _ _).neg
  · exact continuous_pi fun d => cont_cAt Q _ (continuous_const.mul (cY.matrix_elem _ _))
  · exact continuous_pi fun d => cY.matrix_elem _ _
  · exact continuous_pi fun p => cZ.matrix_elem _ _

end ArtinGaloisProofs.IteratedOrbitIntegrability
