import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ExponentialChart
import Gln.ArtinConjecture.GaloisFields.RealGroups.Smoothness.LocalGluing
set_option autoImplicit false
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false

namespace ArtinGaloisProofs.SmoothLocalLogarithm
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open scoped Classical

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)]

abbrev IndexedMatrixFamilies : Type := xPT D j → Matrix (Fin D.N) (Fin D.N) ℂ

theorem smooth_iff_locally_eq_contDiff (φ : (xPT D j → GL (Fin D.N) ℂ) → ℂ) : UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ ↔
    ∀ x, ∃ F : IndexedMatrixFamilies D j → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
      ∀ᶠ y in 𝓝 x, φ y = F ((chartSymmetricPair D j).toLG.r y) := Iff.rfl

theorem r_apply (x : xPT D j → GL (Fin D.N) ℂ) (i : xPT D j) :
    (chartSymmetricPair D j).toLG.r x i = ((x i : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) := rfl

instance finiteDimensional_ambientSpace : FiniteDimensional ℝ (IndexedMatrixFamilies D j) := inferInstance
instance completeSpace_ambientSpace : CompleteSpace (IndexedMatrixFamilies D j) := FiniteDimensional.complete ℝ _

def CoordinatesToMatrices : RealLieAlgebraCoordinates D j →L[ℝ] IndexedMatrixFamilies D j := LinearMap.toContinuousLinearMap
  { toFun := fun Y i => Matrix.of (Y (show EmbeddingsInPhi D j from i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def MatricesToCoordinates : IndexedMatrixFamilies D j →L[ℝ] RealLieAlgebraCoordinates D j := LinearMap.toContinuousLinearMap
  { toFun := fun A i => Matrix.of.symm (A i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem TL_TI_eq_self (A : IndexedMatrixFamilies D j) : CoordinatesToMatrices D j (MatricesToCoordinates D j A) = A := rfl

theorem exp_eval (A : IndexedMatrixFamilies D j) (i : xPT D j) : (exp A) i = exp (A i) :=
  map_exp (Pi.evalRingHom _ i) (continuous_apply i) A

theorem coe_expUnit_eq_exp (A : Matrix (Fin D.N) (Fin D.N) ℂ) :
    ((eU D A : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = exp A :=
  Classical.epsilon_spec (p := fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) = exp A)
    ⟨_, (Matrix.isUnit_exp A).unit_spec⟩

theorem r_xExp (Y : RealLieAlgebraCoordinates D j) : (chartSymmetricPair D j).toLG.r (xExp D j Y) = exp (CoordinatesToMatrices D j Y) := by
  funext i
  rw [r_apply, exp_eval]
  exact coe_expUnit_eq_exp D _

theorem r_mul_xExp (g : xPT D j → GL (Fin D.N) ℂ) (Y : RealLieAlgebraCoordinates D j) :
    (chartSymmetricPair D j).toLG.r (g * xExp D j Y) = (chartSymmetricPair D j).toLG.r g * exp (CoordinatesToMatrices D j Y) := by
  rw [map_mul, r_xExp]

theorem ex_eq (p : xIx D j) (t : ℝ) : (chartSymmetricPair D j).ex ((chartSymmetricPair D j).Y p) t = xExp D j (t • chartBasisCoord D j p) := by
  apply (chartSymmetricPair D j).toLG.emb.injective
  rw [(chartSymmetricPair D j).toLG.r_ex, r_xExp]
  rfl

theorem fwd (φ : (xPT D j → GL (Fin D.N) ℂ) → ℂ) (h : UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ)
    (g : xPT D j → GL (Fin D.N) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => φ (g * xExp D j Y)) := by
  have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : RealLieAlgebraCoordinates D j => (chartSymmetricPair D j).toLG.r g * exp (CoordinatesToMatrices D j Y)) :=
    contDiff_const.mul ((ArtinGaloisProofs.DerivationBracketCommutator.contDiff_exp_banachAlgebra _).comp (CoordinatesToMatrices D j).contDiff)
  have hc : Continuous (fun Y : RealLieAlgebraCoordinates D j => g * xExp D j Y) := by
    rw [(chartSymmetricPair D j).toLG.emb.continuous_iff]
    have e : ((chartSymmetricPair D j).toLG.r ∘ fun Y : RealLieAlgebraCoordinates D j => g * xExp D j Y) =
        fun Y => (chartSymmetricPair D j).toLG.r g * exp (CoordinatesToMatrices D j Y) := funext fun Y => r_mul_xExp D j g Y
    rw [e]
    exact hm.continuous
  refine contDiff_iff_contDiffAt.2 fun Y0 => ?_
  obtain ⟨F, hF, hev⟩ := (smooth_iff_locally_eq_contDiff D j φ).1 h (g * xExp D j Y0)
  have hev' := (hc.tendsto Y0).eventually hev
  refine (hF.comp hm).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hev'] with Y hY
  rw [hY, Function.comp_apply, r_mul_xExp]

theorem bwd (φ : (xPT D j → GL (Fin D.N) ℂ) → ℂ)
    (H : ∀ g, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => φ (g * xExp D j Y))) :
    UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ := by
  rw [smooth_iff_locally_eq_contDiff]
  intro x
  obtain ⟨T, hT, h1, Lg, hLc, hLe⟩ := loc_log (𝔸 := IndexedMatrixFamilies D j)
  let U : Set (IndexedMatrixFamilies D j) := (fun M => (chartSymmetricPair D j).toLG.r x⁻¹ * M) ⁻¹' T
  have hU : IsOpen U := hT.preimage (continuous_const.mul continuous_id)
  have hxU : (chartSymmetricPair D j).toLG.r x ∈ U := by
    show (chartSymmetricPair D j).toLG.r x⁻¹ * (chartSymmetricPair D j).toLG.r x ∈ T
    rw [← map_mul, inv_mul_cancel, map_one]
    exact h1
  let G0 : IndexedMatrixFamilies D j → ℂ := fun M => φ (x * xExp D j (MatricesToCoordinates D j (Lg ((chartSymmetricPair D j).toLG.r x⁻¹ * M))))
  have hG : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 z := fun z hz =>
    (H x).contDiffAt.comp z ((MatricesToCoordinates D j).contDiff.contDiffAt.comp z
      ((hLc _ hz).comp z (contDiffAt_const.mul contDiffAt_id)))
  obtain ⟨F, hF, hFe⟩ := glue hU G0 hG hxU
  refine ⟨F, hF, ?_⟩
  have hr := (chartSymmetricPair D j).toLG.emb.continuous.tendsto x
  filter_upwards [hr.eventually hFe, hr.eventually (hU.mem_nhds hxU)] with y hy hyU
  rw [hy]
  show φ y = φ (x * xExp D j (MatricesToCoordinates D j (Lg ((chartSymmetricPair D j).toLG.r x⁻¹ * (chartSymmetricPair D j).toLG.r y))))
  congr 1
  apply (chartSymmetricPair D j).toLG.emb.injective
  rw [r_mul_xExp, TL_TI_eq_self]
  erw [hLe ((chartSymmetricPair D j).toLG.r x⁻¹ * (chartSymmetricPair D j).toLG.r y) hyU]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem deriv_part (φ : (xPT D j → GL (Fin D.N) ℂ) → ℂ) (h : UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ)
    (g : xPT D j → GL (Fin D.N) ℂ) (p : xIx D j) :
    deriv (fun t : ℝ => φ (g * (chartSymmetricPair D j).ex ((chartSymmetricPair D j).Y p) t)) 0 =
      fderiv ℝ (fun Y : RealLieAlgebraCoordinates D j => φ (g * xExp D j Y)) 0 (chartBasisCoord D j p) := by
  have e : (fun t : ℝ => φ (g * (chartSymmetricPair D j).ex ((chartSymmetricPair D j).Y p) t)) =
      (fun Y : RealLieAlgebraCoordinates D j => φ (g * xExp D j Y)) ∘ (fun t : ℝ => t • chartBasisCoord D j p) := by
    funext t
    simp only [Function.comp_apply, ex_eq]
  rw [e]
  have hd : HasDerivAt (fun t : ℝ => t • chartBasisCoord D j p) (chartBasisCoord D j p) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (chartBasisCoord D j p)
  have hψ := ((fwd D j φ h g).differentiable (by simp) ((0 : ℝ) • chartBasisCoord D j p)).hasFDerivAt
  have := hψ.comp_hasDerivAt (0 : ℝ) hd
  rw [this.deriv, zero_smul]

end ArtinGaloisProofs.SmoothLocalLogarithm
