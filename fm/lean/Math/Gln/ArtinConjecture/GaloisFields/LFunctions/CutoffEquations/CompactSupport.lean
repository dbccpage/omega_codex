import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CutoffOperators
set_option autoImplicit false
open Complex
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem st_zero (y : ℝ) (h : y ≤ 0) : Real.smoothTransition y = 0 := Real.smoothTransition.zero_of_nonpos h
theorem st_one (y : ℝ) (h : 1 ≤ y) : Real.smoothTransition y = 1 := Real.smoothTransition.one_of_one_le h
theorem e0_zero (y : ℝ) (h : 1 ≤ y) : η₀ y = 0 := by unfold η₀; exact st_zero _ (by linarith)
theorem e0_one (y : ℝ) (h : y ≤ 0) : η₀ y = 1 := by unfold η₀; exact st_one _ (by linarith)
theorem e0_smooth : ContDiff ℝ ∞ η₀ := by
  unfold η₀
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem ηP_lo (x ν : ℝ) (h : ν ≤ -1) : ArtinGalois.A9.ηP W i x ν = 0 := by
  simp [ArtinGalois.A9.ηP, st_zero (ν + 1) (by linarith)]
theorem ηP_hi (x ν : ℝ) (h : x * ArtinGalois.A9.lX W i + 1 ≤ ν) : ArtinGalois.A9.ηP W i x ν = 0 := by
  simp [ArtinGalois.A9.ηP, e0_zero (ν - x * ArtinGalois.A9.lX W i) (by linarith)]
theorem ηP_one (x ν : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ x * ArtinGalois.A9.lX W i) : ArtinGalois.A9.ηP W i x ν = 1 := by
  simp [ArtinGalois.A9.ηP, st_one (ν + 1) (by linarith), e0_one (ν - x * ArtinGalois.A9.lX W i) (by linarith)]

theorem ηlo_hi (ν : ℝ) (h : ArtinGalois.A9.lX W i / 20 + 1 ≤ ν) : ArtinGalois.A9.ηlo W i ν = 0 := by
  simp [ArtinGalois.A9.ηlo, e0_zero (ν - ArtinGalois.A9.lX W i / 20) (by linarith)]
theorem ηhi_hi (ν : ℝ) (h : (aa B : ℝ) * ArtinGalois.A9.lX W i + 2 ≤ ν) : ArtinGalois.A9.ηhi W i ν = 0 := by
  simp [ArtinGalois.A9.ηhi, e0_zero (ν - aa B * ArtinGalois.A9.lX W i - 1) (by linarith)]
theorem ηlo_lo (ν : ℝ) (h : ν ≤ -((2 * aa B + 3) * ArtinGalois.A9.lX W i) - 1) : ArtinGalois.A9.ηlo W i ν = 0 := by
  simp [ArtinGalois.A9.ηlo, st_zero (ν + (2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) (by linarith)]
theorem ηhi_lo (ν : ℝ) (h : ν ≤ ArtinGalois.A9.lX W i / 20) : ArtinGalois.A9.ηhi W i ν = 0 := by
  simp [ArtinGalois.A9.ηhi, e0_one (ν - ArtinGalois.A9.lX W i / 20) (by linarith)]

theorem ηlo_add_hi (ν : ℝ) (h0 : -((2 * aa B + 3) * ArtinGalois.A9.lX W i) ≤ ν) (h1 : ν ≤ aa B * ArtinGalois.A9.lX W i + 1) :
    ArtinGalois.A9.ηlo W i ν + ArtinGalois.A9.ηhi W i ν = 1 := by
  simp only [ArtinGalois.A9.ηlo, ArtinGalois.A9.ηhi, st_one (ν + (2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) (by linarith),
    e0_one (ν - aa B * ArtinGalois.A9.lX W i - 1) (by linarith)]
  push_cast; ring

theorem ηP_smooth (x : ℝ) : ContDiff ℝ ∞ (ArtinGalois.A9.ηP W i x) := by
  unfold ArtinGalois.A9.ηP
  refine ofRealCLM.contDiff.comp ?_
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (e0_smooth.comp (contDiff_id.sub contDiff_const))
theorem ηlo_smooth : ContDiff ℝ ∞ (ArtinGalois.A9.ηlo W i) := by
  unfold ArtinGalois.A9.ηlo
  refine ofRealCLM.contDiff.comp ?_
  refine ContDiff.mul ?_ ?_
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact e0_smooth.comp (by fun_prop)
theorem ηhi_smooth : ContDiff ℝ ∞ (ArtinGalois.A9.ηhi W i) := by
  unfold ArtinGalois.A9.ηhi
  refine ofRealCLM.contDiff.comp ?_
  refine ContDiff.mul ?_ ?_
  · exact e0_smooth.comp (by fun_prop)
  · exact contDiff_const.sub (e0_smooth.comp (by fun_prop))

theorem ηP_cpt (x : ℝ) : HasCompactSupport (ArtinGalois.A9.ηP W i x) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := x * ArtinGalois.A9.lX W i + 1)) fun ν hν => ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hν
  rcases hν with h | h
  · exact ηP_lo W i x ν h.le
  · exact ηP_hi W i x ν h.le
theorem ηlo_cpt : HasCompactSupport (ArtinGalois.A9.ηlo W i) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -((2 * aa B + 3) * ArtinGalois.A9.lX W i) - 1)
    (b := ArtinGalois.A9.lX W i / 20 + 1)) fun ν hν => ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hν
  rcases hν with h | h
  · exact ηlo_lo W i ν h.le
  · exact ηlo_hi W i ν h.le
theorem ηhi_cpt : HasCompactSupport (ArtinGalois.A9.ηhi W i) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := ArtinGalois.A9.lX W i / 20)
    (b := (aa B : ℝ) * ArtinGalois.A9.lX W i + 2)) fun ν hν => ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hν
  rcases hν with h | h
  · exact ηhi_lo W i ν h.le
  · exact ηhi_hi W i ν h.le

end ArtinGaloisProofs.FirstCutoffEquation
