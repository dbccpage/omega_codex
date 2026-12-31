import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.ChevalleyEilenbergLinearity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ClosedZeroForms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem contDiff_nat_parametric_intervalIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : E × ℝ → F),
      ContDiff ℝ ArtinGaloisProofs.drd.sm g → ContDiff ℝ m (fun y => ∫ s in (0:ℝ)..1, g (y, s))
  | 0, F, _, _, _, g, hg => by
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y s => g (y, s)) hg.continuous 0 1
  | m + 1, F, _, _, _, g, hg => by
    let g' : E × ℝ → E →L[ℝ] F := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hg' : ContDiff ℝ ArtinGaloisProofs.drd.sm g' := (hg.fderiv_right (m := ArtinGaloisProofs.drd.sm) le_rfl).clm_comp contDiff_const
    have hd : ∀ y, HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, g (y, s)) (∫ s in (0:ℝ)..1, g' (y, s)) y := fun y => by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall y 1).prod isCompact_Icc).exists_bound_of_continuousOn
        (f := g') (s := Metric.closedBall y 1 ×ˢ Set.Icc (0:ℝ) 1) hg'.continuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F' := fun y s => g' (y, s)) (bound := fun _ => C)
        (Metric.closedBall_mem_nhds y one_pos) (Eventually.of_forall fun z => (hg.continuous.comp (Continuous.prodMk_right z)).aestronglyMeasurable)
        ((hg.continuous.comp (Continuous.prodMk_right y)).intervalIntegrable 0 1)
        (hg'.continuous.comp (Continuous.prodMk_right y)).aestronglyMeasurable ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun t ht z hz => hC (z, t) ⟨hz, ?_⟩
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact Set.Ioc_subset_Icc_self ht
      · exact Eventually.of_forall fun t _ z _ =>
          ((hg.differentiable (by simp) (z, t)).hasFDerivAt).comp z (hasFDerivAt_prodMk_left z t)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hd y).differentiableAt, fun h => by simp at h, ?_⟩
    rw [show fderiv ℝ (fun y => ∫ s in (0:ℝ)..1, g (y, s)) = fun y => ∫ s in (0:ℝ)..1, g' (y, s) from funext fun y => (hd y).fderiv]
    exact contDiff_nat_parametric_intervalIntegral m g' hg'

theorem contDiff_intervalIntegral_smooth_endpoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : E × ℝ → ℂ)
    (hg : ContDiff ℝ ArtinGaloisProofs.drd.sm g) (T : E → ℝ) (hT : ContDiff ℝ ArtinGaloisProofs.drd.sm T) :
    ContDiff ℝ ArtinGaloisProofs.drd.sm (fun y => ∫ w in (0:ℝ)..T y, g (y, w)) := by
  have e : (fun y => ∫ w in (0:ℝ)..T y, g (y, w)) = fun y => T y • ∫ s in (0:ℝ)..1, g (y, T y * s) := by
    funext y
    rw [intervalIntegral.smul_integral_comp_mul_left (fun w => g (y, w)), mul_zero, mul_one]
  rw [e]
  refine hT.smul ?_
  rw [contDiff_infty]
  exact fun m => contDiff_nat_parametric_intervalIntegral m (fun p : E × ℝ => g (p.1, T p.1 * p.2))
    (hg.comp (contDiff_fst.prodMk ((hT.comp contDiff_fst).mul contDiff_snd)))

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem commute_centralDirection_matrix (ι : D.K →+* ℂ) (M : Matrix (Fin D.N) (Fin D.N) ℂ) : Commute (zV D j ι) M := by
  unfold zV; split_ifs
  · exact Commute.one_left M
  · exact (Commute.one_left M).neg_left

theorem conjTranspose_centralDirection (ι : D.K →+* ℂ) : (zV D j ι)ᴴ = zV D j ι := by
  unfold zV; split_ifs <;> simp

theorem centralDirection_conj_eq_neg (ι : D.K →+* ℂ) : zV D j (cj D ι) = -zV D j ι := by
  have h := ArtinGaloisProofs.drd.phi_xor D j ι
  unfold zV
  by_cases hp : Phi D j ι
  · rw [if_pos hp, if_neg (h.1 hp)]
  · rw [if_neg hp, if_pos (by tauto), neg_neg]

def Z1 : RealLieAlgebraCoordinates D j := Y1 D j (zV D j)

theorem secondComponent_centralVector : Y2 D j (zV D j) = 0 := by
  funext p a b
  simp [Y2, centralDirection_conj_eq_neg, conjTranspose_centralDirection, Matrix.conjTranspose_neg]

theorem rl_Z1_eq_centralDirection : rl D j (Z1 D j) = zV D j := by
  funext ι
  rw [Z1, ArtinGaloisProofs.drd.rl_Y1_eq_skewHermitian_part, centralDirection_conj_eq_neg, Matrix.conjTranspose_neg, conjTranspose_centralDirection, sub_neg_eq_add, smul_add, ← add_smul]
  norm_num

def cA (t : ℝ) : RamanujanSelberg.G D.K D.N := ex D j (t • Z1 D j)

def cK (t : ℝ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ := ArtinGaloisProofs.drd.kap D j (Z1 D j) t

theorem cK_val_eq_exp (t : ℝ) (ι : D.K →+* ℂ) :
    ((cK D j t ι : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp ((t : ℂ) • zV D j ι) := by
  rw [cK, ArtinGaloisProofs.drd.kap, ArtinGaloisProofs.drd.coe_eU_eq_exp₂, rl_Z1_eq_centralDirection]

theorem mul_cK_comm (t : ℝ) (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : κ * cK D j t = cK D j t * κ := by
  funext ι; ext1
  simp only [Pi.mul_apply, Units.val_mul, cK_val_eq_exp]
  exact (((commute_centralDirection_matrix D j ι _).smul_left (t : ℂ)).exp_left).eq.symm

theorem cK_add_eq_mul (s t : ℝ) : cK D j (s + t) = cK D j s * cK D j t := by
  funext ι; ext1
  simp only [Pi.mul_apply, Units.val_mul, cK_val_eq_exp]
  rw [Complex.ofReal_add, add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)]

theorem cK_zero_eq_one : cK D j 0 = 1 := ArtinGaloisProofs.drd.kap_zero D j _

theorem adjoint_centralVector (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : ad D κ (zV D j) = zV D j := by
  funext ι
  show (κ ι).val * zV D j ι * ((κ ι)⁻¹).val = zV D j ι
  rw [← (commute_centralDirection_matrix D j ι _).eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem bracket_centralVector (X : ComplexLieAlgebraCoordinates D) : complexLieBracket D (zV D j) X = 0 := by
  funext ι; simp only [complexLieBracket, Pi.zero_apply]; rw [(commute_centralDirection_matrix D j ι _).eq, sub_self]

theorem ex_mul_cA (Y : RealLieAlgebraCoordinates D j) (t : ℝ) : ex D j Y * cA D j t = ex D j (Y + t • Z1 D j) := by
  conv_rhs => rw [← mul_one (ex D j _), ← ArtinGaloisProofs.drd.ex_zero D j]
  refine ArtinGaloisProofs.drd.ex_mul_eq D j _ _ _ _ ?_
  rw [ArtinGaloisProofs.drd.expCoord_zero, mul_one]
  funext ι
  have hz : Matrix.of ((t • Z1 D j) ι) = (t : ℂ) • zV D j ι.1 := by
    rw [← rl_Z1_eq_centralDirection D j, ← ArtinGaloisProofs.drd.lieComponent_eq_of_mem_cmType D j (t • Z1 D j) ι.1 ι.2, ArtinGaloisProofs.drd.rl_real_smul]
  show NormedSpace.exp (Matrix.of (Y ι)) * NormedSpace.exp (Matrix.of ((t • Z1 D j) ι)) =
    NormedSpace.exp (Matrix.of (Y ι) + Matrix.of ((t • Z1 D j) ι))
  rw [hz, Matrix.exp_add_of_commute _ _ (((commute_centralDirection_matrix D j ι.1 _).symm).smul_right _)]

theorem auxiliaryMap_add (s t : ℝ) : cA D j s * cA D j t = cA D j (s + t) := by
  show ex D j _ * _ = _
  rw [ex_mul_cA, ← add_smul]; rfl

theorem cA_zero_eq_one : cA D j 0 = 1 := by rw [cA, zero_smul, ArtinGaloisProofs.drd.ex_zero]

theorem cA_mul_comm_of_finOne {h : RamanujanSelberg.G D.K D.N} (hh : ArtinGaloisProofs.drd.FinOne D h) (t : ℝ) : cA D j t * h = h * cA D j t := by
  refine ArtinGaloisProofs.drd.eq_of_twistedCoord_eq_on_cmType D j (ArtinGaloisProofs.drd.finOne_mul D (ArtinGaloisProofs.drd.ex_fin D j _) hh) (ArtinGaloisProofs.drd.finOne_mul D hh (ArtinGaloisProofs.drd.ex_fin D j _))
    fun ι _ => ?_
  rw [ArtinGaloisProofs.drd.twistedCoord_mul_eq, ArtinGaloisProofs.drd.twistedCoord_mul_eq]
  have e := (ArtinGaloisProofs.drd.kap_inf D j (Z1 D j) t).2 ι
  ext1
  simp only [Units.val_mul]
  rw [show twistedInfiniteCoordinate D j ι (cA D j t) = cK D j t ι from e, cK_val_eq_exp]
  exact (((commute_centralDirection_matrix D j ι _).smul_left (t : ℂ)).exp_left).eq

theorem hasDerivAt_mul_cA {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (x : RamanujanSelberg.G D.K D.N) :
    HasDerivAt (fun t : ℝ => F (x * cA D j t)) (dC D j F (zV D j) x) 0 := by
  have h := ArtinGaloisProofs.DeRhamAugmentation₂.smooth_line D j (fun Y => F (x * ex D j Y)) (hF x) (Z1 D j)
  have e : dC D j F (zV D j) x = fderiv ℝ (fun Y => F (x * ex D j Y)) 0 (Z1 D j) := by
    simp only [dC, rightDerivative₃, secondComponent_centralVector, map_zero, mul_zero, add_zero]; rfl
  rw [e]; exact h

theorem contDiff_dual_rep_cK_neg {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (w : V) (ℓ : Module.Dual ℂ V) :
    ContDiff ℝ ArtinGaloisProofs.drd.sm (fun t : ℝ => ℓ (ρi (cK D j (-t)) w)) := by
  have e : (fun t : ℝ => ℓ (ρi (cK D j (-t)) w)) =
      (fun Y : RealLieAlgebraCoordinates D j => ℓ (ρi (fun ι => eU D (-(rl D j Y ι))) w)) ∘ (fun t : ℝ => t • Z1 D j) := by
    funext t
    simp only [Function.comp_apply]
    congr 3
    funext ι
    simp [cK, ArtinGaloisProofs.drd.kap, ArtinGaloisProofs.drd.rl_real_smul]
  rw [e]
  exact (ArtinGaloisProofs.DeRhamAugmentation₂.smooth_neg hE w ℓ (n := ArtinGaloisProofs.drd.sm)).comp (contDiff_id.smul contDiff_const)

end ArtinGaloisProofs.CentralOneFormRepresentative
