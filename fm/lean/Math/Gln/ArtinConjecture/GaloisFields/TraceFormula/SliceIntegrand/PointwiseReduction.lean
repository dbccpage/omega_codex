import Gln.ArtinConjecture.GaloisFields.Statements.Slices.KernelContinuity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.LocalConstancy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.MinimalSlice
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanCoordinate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.DecayReduction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SlicePointwiseRegularity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.SD

def abI {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (a : RamanujanSelberg.G k r) : ℝ :=
  ∏ w : InfinitePlace k, ‖(cI w a).det‖ ^ 2

def abF {k : Fld} [NumberField k] {r : ℕ} (a : RamanujanSelberg.G k r) : ℝ := ∏ᶠ w, localAbsDet a w

def SmoothIntegrandFactor {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (Φa : RamanujanSelberg.G k N → ℂ) (p : ℝ)
    (b : SliceIntegrationDomain g N r) (a : RamanujanSelberg.G k r) : ℂ :=
  ((abI a ^ p : ℝ) : ℂ) * Φa (sP g N r a b)

def Smooth : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n κ : ℕ)
  (l : (k →+* ℂ) → Multiset ℤ) (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ (p : ℝ) (j : ℕ), ∃ C : ℝ,
  ∀ r ∈ Finset.Icc 1 n, ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j →
    (∀ a b, ‖der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) a‖ ≤ C * abI a ^ p * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ d.length *
      ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ))) ∧
    (∀ b, Continuous (der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b))) ∧
    (∀ a, Continuous fun b => der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) a) ∧
    (∀ (x : LieAlgebraBasisIndex k r) a b, DifferentiableAt ℝ (fun s : ℝ => der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) (eT a x s)) 0)

def FinitePartLocallyConstant : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ),
  (∀ t : ValuationSlice k, IsClopen {a : RamanujanSelberg.G k r | cnd t a}) ∧ Continuous (fun a : RamanujanSelberg.G k r => abF a)

def CoordinatesContinuous : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), r ≤ N →
  Continuous (fun a : RamanujanSelberg.G k r => mm N a) ∧ Continuous (uu g N r) ∧
  ∀ f : SliceIntegrationDomain g N r → ℂ, Continuous f → AEStronglyMeasurable f (meas g N r)

end ArtinGalois.AutomorphicHeckeAnalysis.SlicePointwiseRegularity

namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.SD ArtinGalois.AutomorphicHeckeAnalysis.SlicePointwiseRegularity

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem finprod_pos' {ι : Type*} {f : ι → ℝ} (h : ∀ i, 0 < f i) : 0 < ∏ᶠ i, f i := by
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun i _ => h i
  · exact one_pos

theorem finiteAbs_pos₂ {r : ℕ} (a : RamanujanSelberg.G k r) : 0 < abF a :=
  finprod_pos' fun w => norm_pos_iff.2 (ArtinGaloisProofs.SliceMinorEstimates.det_ne w a)

theorem archimedeanAbs_pos {r : ℕ} (a : RamanujanSelberg.G k r) : 0 < abI a :=
  Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 (ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_mem_invertibleMatrices w a).ne_zero) 2

theorem blockEmbedding_val₂ {N r : ℕ} (hr : r ≤ N) (a : RamanujanSelberg.G k r) : (mm N a).val = ArtinGaloisProofs.SliceMinorEstimates.blk a.val :=
  ArtinGaloisProofs.SliceMinorEstimates.unitOfMatrix_val₂ _ (ArtinGaloisProofs.SliceMinorEstimates.isUnit_blk hr _ a.isUnit)

theorem finitePart_blockEmbedding_congr {N r : ℕ} (hr : r ≤ N) {x y : RamanujanSelberg.G k r} (h : ArtinGaloisProofs.ThetaRegularity.fp x = ArtinGaloisProofs.ThetaRegularity.fp y) :
    ArtinGaloisProofs.ThetaRegularity.fp (mm N x) = ArtinGaloisProofs.ThetaRegularity.fp (mm N y) := by
  rw [ArtinGaloisProofs.ThetaRegularity.fp_eq] at h ⊢
  intro i j
  rw [blockEmbedding_val₂ hr, blockEmbedding_val₂ hr]
  simp only [ArtinGaloisProofs.SliceMinorEstimates.blk, Matrix.of_apply]
  split_ifs
  · exact h _ _
  · rfl
  · rfl

theorem localAbsDet_mul_jC {r : ℕ} (x : RamanujanSelberg.G k r) (w : InfinitePlace k) (h : GL (Fin r) ℂ) (v : RamanujanSelberg.Pl k) :
    localAbsDet (x * complexPlaceInclusion₂ w h) v = localAbsDet x v := by
  unfold localAbsDet; rw [ArtinGaloisProofs.ThetaRegularity.cpt_of_fp (ArtinGaloisProofs.ThetaRegularity.finitePart_mul_complexPlaceEmbedding x w h) v]

theorem cnd_mul_jC_iff {r : ℕ} (t : ValuationSlice k) (x : RamanujanSelberg.G k r) (w : InfinitePlace k) (h : GL (Fin r) ℂ) :
    cnd t (x * complexPlaceInclusion₂ w h) ↔ cnd t x := by
  unfold cnd avF; simp only [localAbsDet_mul_jC]

theorem finiteAbs_mul_infinite_embedding {r : ℕ} (x : RamanujanSelberg.G k r) (w : InfinitePlace k) (h : GL (Fin r) ℂ) : abF (x * complexPlaceInclusion₂ w h) = abF x := by
  unfold abF; simp only [localAbsDet_mul_jC]

theorem adelicSliceBasePoint_mem_symmetricSpace (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (h2 : 2 * r ≤ N) :
    g.InAdelicSymmetricSpace (GlobalChoices.un (ArtinGaloisProofs.SliceMinorEstimates.adelicSliceBasePoint (k := k) N r)) := by
  show _ * g.bar _ = 1
  rw [ArtinGaloisProofs.SliceMinorEstimates.s0_bar g h2, ArtinGaloisProofs.SliceMinorEstimates.s0_sq h2]

theorem slicePoint_mem_symmetricSpace (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (h2 : 2 * r ≤ N) (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r) :
    g.InAdelicSymmetricSpace (sP g N r a b) :=
  ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g (adelicSliceBasePoint_mem_symmetricSpace hcs g h2) _

theorem finitePart_slicePoint_mul_infinite (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (hr : r ≤ N) (x : RamanujanSelberg.G k r) (w : InfinitePlace k)
    (h : GL (Fin r) ℂ) (b : SliceIntegrationDomain g N r) :
    ArtinGaloisProofs.ThetaRegularity.fp (sP g N r (x * complexPlaceInclusion₂ w h) b) = ArtinGaloisProofs.ThetaRegularity.fp (sP g N r x b) := by
  apply ArtinGaloisProofs.ThetaRegularity.fp_act hcs
  rw [map_mul, map_mul, finitePart_blockEmbedding_congr hr (ArtinGaloisProofs.ThetaRegularity.finitePart_mul_complexPlaceEmbedding x w h)]

def InvariantIntegrandFactor (g : GlobalChoices k) (N r : ℕ) (Φf : RamanujanSelberg.G k N → ℂ) (q : ℝ) (t : ValuationSlice k) (b : SliceIntegrationDomain g N r) (a : RamanujanSelberg.G k r) : ℂ :=
  (if cnd t a then ((abF a ^ q : ℝ) : ℂ) else 0) * (Φf (sP g N r a b) * ((g.Z N).χ (uu g N r b))⁻¹)

theorem Bf_mul_jC (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (h2 : 2 * r ≤ N) (Φf : RamanujanSelberg.G k N → ℂ)
    (hΦf : ∀ s s' : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s')
    (q : ℝ) (t : ValuationSlice k) (b : SliceIntegrationDomain g N r) (x : RamanujanSelberg.G k r) (w : InfinitePlace k) (h : GL (Fin r) ℂ) :
    InvariantIntegrandFactor g N r Φf q t b (x * complexPlaceInclusion₂ w h) = InvariantIntegrandFactor g N r Φf q t b x := by
  have hr : r ≤ N := by omega
  unfold InvariantIntegrandFactor
  rw [finiteAbs_mul_infinite_embedding, hΦf _ _ (slicePoint_mem_symmetricSpace hcs g h2 _ b) (slicePoint_mem_symmetricSpace hcs g h2 _ b)
    (fun w' => ArtinGaloisProofs.ThetaRegularity.cpt_of_fp (finitePart_slicePoint_mul_infinite hcs g hr x w h b) w')]
  simp only [cnd_mul_jC_iff]

theorem gi_eq (g : GlobalChoices k) (N r : ℕ) (Φa Φf : RamanujanSelberg.G k N → ℂ) (M : ℝ) (t : ValuationSlice k) (b : SliceIntegrationDomain g N r) :
    (fun a' => SliceIntegrand g N r (Φa * Φf) M t a' b) =
      SmoothIntegrandFactor g N r Φa (((N : ℝ) - r - 1) / 2 + M) b * InvariantIntegrandFactor g N r Φf (((N : ℝ) - r - 1) / 2 + M) t b := by
  funext a
  simp only [SliceIntegrand, SmoothIntegrandFactor, InvariantIntegrandFactor, Pi.mul_apply]
  split_ifs with hc
  · have hpos : 0 < ab a := mul_pos (finiteAbs_pos₂ a) (archimedeanAbs_pos a)
    have hne : ((ab a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    rw [← Complex.cpow_add _ _ hne]
    have e : ((N : ℂ) - r - 1) / 2 + (M : ℂ) = (((((N : ℝ) - r - 1) / 2 + M) : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_cpow hpos.le, show ab a = abF a * abI a from rfl,
      Real.mul_rpow (finiteAbs_pos₂ a).le (archimedeanAbs_pos a).le]
    push_cast; ring
  · simp

theorem F_cont (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N r : ℕ} (h2 : 2 * r ≤ N) (Φf : RamanujanSelberg.G k N → ℂ)
    (hΦf : ∀ s s' : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s')
    {B : ℝ} {Lv : ℕ} {y : ℕ → ℝ} (hSz : Size g Φf B Lv y) :
    Continuous fun x : RamanujanSelberg.G k N => Φf (g.act (GlobalChoices.un (ArtinGaloisProofs.SliceMinorEstimates.adelicSliceBasePoint (k := k) N r)) x) := by
  have hS0 := adelicSliceBasePoint_mem_symmetricSpace hcs g h2
  refine ArtinGaloisProofs.ThetaRegularity.locCst k N Lv _ hSz.pos (hSz.lev _ hS0) fun y y' hyy => ?_
  exact hΦf _ _ (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hS0 y) (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hS0 y')
    fun w => ArtinGaloisProofs.ThetaRegularity.cpt_of_fp (ArtinGaloisProofs.ThetaRegularity.fp_act hcs g _ (ArtinGaloisProofs.ThetaRegularity.fp_eq.2 hyy)) w

theorem chi_cont (g : GlobalChoices k) {N r : ℕ} (hu : Continuous (uu g N r)) :
    Continuous fun b => ((g.Z N).χ (uu g N r b))⁻¹ := by
  have hc : Continuous fun b => (g.Z N).χ (uu g N r b) := by
    unfold Fix.χ
    refine continuous_subtype_val.comp ((g.Z N).cont.comp ?_)
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact (Units.continuous_val.comp hu).matrix_elem i j
    · exact continuous_const
  exact hc.inv₀ fun b => Circle.coe_ne_zero _
end

section
theorem pointwise_kernel_bound_of_smooth (hS : Smooth) (hF : FinitePartLocallyConstant) (hB : CoordinatesContinuous) : ArtinGalois.AutomorphicHeckeAnalysis.SD.IntegrandPointwiseDifferentiable := by
  intro hAR hUni hcs k _ _ g n hBF
  refine ⟨0, fun κ _ l Φa hA M j => ?_⟩
  choose Cf hCf using hS hcs k g n κ l Φa hA
  refine ⟨∑ r ∈ Finset.range (n + 1), |Cf ((((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M) j|,
    fun Φf B Lv y hB1 hΦf hSz r hr t d hd => ?_⟩
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.1 hr
  have h2 : 2 * r ≤ 2 * n + 1 := by omega
  have hrN : r ≤ 2 * n + 1 := by omega
  set p : ℝ := (((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M with hp
  obtain ⟨hbd, hca, hcb, hdiff⟩ := hCf p j r hr d hd
  have hCle : Cf p j ≤ ∑ r ∈ Finset.range (n + 1), |Cf ((((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M) j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r : ℕ => |Cf ((((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M) j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have hE : ∀ b, der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) =
      der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) * InvariantIntegrandFactor g (2 * n + 1) r Φf p t b := fun b => by
    rw [gi_eq]
    exact ArtinGaloisProofs.ThetaRegularity.der_mul_of_jC_invariant d _ _ fun x w h => Bf_mul_jC hcs g h2 Φf hΦf _ t b x w h
  have hFc := F_cont hcs g h2 Φf hΦf hSz
  obtain ⟨hmm, huu, hmeas⟩ := hB k g (2 * n + 1) r hrN
  refine ⟨fun a b => ?_, fun a => ?_, fun hlt x a b => ?_⟩
  · rw [hE b, Pi.mul_apply, norm_mul]
    have hT : 0 ≤ abI a ^ p * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ d.length *
        ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (archimedeanAbs_pos a).le _)
        (pow_nonneg (by linarith [ArtinGaloisProofs.SliceMajorantDecay.zero_le_TB g (2 * n + 1) r b]) _))
        (Finset.prod_nonneg fun w _ => Real.rpow_nonneg (ArtinGaloisProofs.ThetaRegularity.mnorm_nonneg _) _)
    by_cases hc : cnd t a
    · have hBf : ‖InvariantIntegrandFactor g (2 * n + 1) r Φf p t b a‖ = abF a ^ p * ‖Φf (sP g (2 * n + 1) r a b)‖ := by
        unfold InvariantIntegrandFactor
        rw [if_pos hc, norm_mul, norm_mul, norm_inv, Fix.χ, Circle.norm_coe, inv_one, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (finiteAbs_pos₂ a).le _)]
      rw [hBf]
      have hF0 : 0 ≤ abF a ^ p * ‖Φf (sP g (2 * n + 1) r a b)‖ :=
        mul_nonneg (Real.rpow_nonneg (finiteAbs_pos₂ a).le _) (norm_nonneg _)
      calc ‖der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) a‖ * (abF a ^ p * ‖Φf (sP g (2 * n + 1) r a b)‖)
          ≤ (Cf p j * (abI a ^ p * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ d.length *
              ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ)))) *
            (abF a ^ p * ‖Φf (sP g (2 * n + 1) r a b)‖) := by
            refine mul_le_mul_of_nonneg_right ?_ hF0
            have := hbd a b; simp only [mul_assoc] at this ⊢; exact this
        _ ≤ _ * (abI a ^ p * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ d.length *
              ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a b)) ^ (-(κ : ℝ))) *
            (abF a ^ p * ‖Φf (sP g (2 * n + 1) r a b)‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hT) hF0
        _ = _ := by
            unfold IntegrandDerivativeMajorant
            rw [if_pos hc, show ab a = abF a * abI a from rfl, Real.mul_rpow (finiteAbs_pos₂ a).le (archimedeanAbs_pos a).le]
            ring
    · have hBf : InvariantIntegrandFactor g (2 * n + 1) r Φf p t b a = 0 := by unfold InvariantIntegrandFactor; rw [if_neg hc, zero_mul]
      have hM : IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ d.length t a b = 0 := by unfold IntegrandDerivativeMajorant; rw [if_neg hc]; ring
      rw [hBf, hM]; simp
  · have e : (fun b => der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) a) =
        fun b => der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) a * InvariantIntegrandFactor g (2 * n + 1) r Φf p t b a := by
      funext b; rw [hE b]; rfl
    rw [e]
    refine hmeas _ ((hcb a).mul (continuous_const.mul ((hFc.comp (continuous_const.mul huu)).mul (chi_cont g huu))))
  · have e : (fun s : ℝ => der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) (eT a x s)) =
        fun s => der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) (eT a x s) * InvariantIntegrandFactor g (2 * n + 1) r Φf p t b a := by
      funext s; rw [hE b, Pi.mul_apply]; congr 1
      exact Bf_mul_jC hcs g h2 Φf hΦf _ t b a _ _
    rw [e]
    exact (hdiff x a b).mul_const _

theorem slice_pointwise_continuity_of_smooth (hS : Smooth) (hF : FinitePartLocallyConstant) (hB : CoordinatesContinuous) : ArtinGalois.AutomorphicHeckeAnalysis.SD.IntegrandPointwiseContinuous := by
  intro hAR hUni hcs k _ _ g n hBF
  refine ⟨0, fun κ _ l Φa hA M Φf B Lv y hB1 hΦf hSz r hr t d b => ?_⟩
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.1 hr
  have h2 : 2 * r ≤ 2 * n + 1 := by omega
  have hrN : r ≤ 2 * n + 1 := by omega
  set p : ℝ := (((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M with hp
  obtain ⟨C, hC⟩ := hS hcs k g n κ l Φa hA p d.length
  obtain ⟨-, hca, -, -⟩ := hC r hr d le_rfl
  have hE : der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) =
      der d (SmoothIntegrandFactor g (2 * n + 1) r Φa p b) * InvariantIntegrandFactor g (2 * n + 1) r Φf p t b := by
    rw [gi_eq]
    exact ArtinGaloisProofs.ThetaRegularity.der_mul_of_jC_invariant d _ _ fun x w h => Bf_mul_jC hcs g h2 Φf hΦf _ t b x w h
  obtain ⟨hmm, huu, -⟩ := hB k g (2 * n + 1) r hrN
  obtain ⟨hcl, habF⟩ := hF k r
  rw [hE]
  refine (hca b).mul (Continuous.mul ?_ ?_)
  · refine Continuous.if ?_ ?_ continuous_const
    · intro a ha; rw [(hcl t).frontier_eq] at ha; exact absurd ha (Set.notMem_empty a)
    · exact Complex.continuous_ofReal.comp (habF.rpow_const fun a => Or.inl (finiteAbs_pos₂ a).ne')
  · exact (F_cont hcs g h2 Φf hΦf hSz).comp (hmm.mul continuous_const) |>.mul continuous_const

theorem slice_pointwise_of_smooth_of_locallyConstant (hS : Smooth) (hF : FinitePartLocallyConstant) (hB : CoordinatesContinuous) : ArtinGalois.AutomorphicHeckeAnalysis.SD.IntegrandDifferentiableContinuous :=
  ⟨pointwise_kernel_bound_of_smooth hS hF hB, slice_pointwise_continuity_of_smooth hS hF hB⟩
end
end ArtinGaloisProofs.BlockRightDerivatives
