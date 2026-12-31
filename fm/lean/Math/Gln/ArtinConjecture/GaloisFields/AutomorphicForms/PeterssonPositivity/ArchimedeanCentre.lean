import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonPositivity.IntegralPart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

def ainf (k : Fld) [NumberField k] [IsCMField k] (t : ℝ) : RamanujanSelberg.Ad k :=
  (fun w => (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (t : ℂ), 1)

theorem ainf_mul (s t : ℝ) : ainf k s * ainf k t = ainf k (s * t) := by
  refine Prod.ext (funext fun w => ?_) (mul_one _)
  show (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (s : ℂ) *
    (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (t : ℂ) =
    (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm ((s * t : ℝ) : ℂ)
  rw [← map_mul, Complex.ofReal_mul]

theorem ainf_one : ainf k 1 = 1 := by
  refine Prod.ext (funext fun w => ?_) rfl
  show (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm ((1 : ℝ) : ℂ) = 1
  rw [Complex.ofReal_one, map_one]

def archimedeanScalarIdele (k : Fld) [NumberField k] [IsCMField k] {t : ℝ} (ht : t ≠ 0) : (RamanujanSelberg.Ad k)ˣ :=
  ⟨ainf k t, ainf k t⁻¹, by rw [ainf_mul, mul_inv_cancel₀ ht, ainf_one], by rw [ainf_mul, inv_mul_cancel₀ ht, ainf_one]⟩

theorem avf_dia_zinf_mul {N : ℕ} {t : ℝ} (ht : t ≠ 0) (x : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) :
    localAbsDet (RamanujanSelberg.blockScalarDiagonal N (archimedeanScalarIdele k ht) * x) w = localAbsDet x w := by
  show ‖(cpt w (RamanujanSelberg.blockScalarDiagonal N (archimedeanScalarIdele k ht) * x)).val.det‖ = ‖(cpt w x).val.det‖
  rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]
  have : (cpt w (RamanujanSelberg.blockScalarDiagonal N (archimedeanScalarIdele k ht) : RamanujanSelberg.G k N)).val = 1 := by
    show (RamanujanSelberg.blockScalarDiagonal N (archimedeanScalarIdele k ht) : RamanujanSelberg.G k N).val.map (fun a => a.2 w) = 1
    rw [ArtinGaloisProofs.F8B_cen.val_scalarGL, Matrix.diagonal_map (by rfl)]
    show Matrix.diagonal (fun _ => (1 : w.adicCompletion k)) = 1
    exact Matrix.diagonal_one
  rw [this, Matrix.det_one, norm_one, one_mul]

theorem norm_det_cI_dia_zinf {N : ℕ} {t : ℝ} (ht : t ≠ 0) (w : InfinitePlace k) :
    ‖(cI w (RamanujanSelberg.blockScalarDiagonal N (archimedeanScalarIdele k ht) : RamanujanSelberg.G k N)).det‖ = |t| ^ N := by
  rw [ArtinGaloisProofs.SliceMinorEstimates.complexComponent_eq_map_adeleToComplexHom, ArtinGaloisProofs.F8B_cen.val_scalarGL, Matrix.diagonal_map (map_zero _), Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]
  congr 1
  show ‖(ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))
    ((ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (t : ℂ))‖ = |t|
  rw [RingEquiv.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs]

theorem ab_dia_zinf_mul {N : ℕ} {t : ℝ} (ht : t ≠ 0) (x : RamanujanSelberg.G k N) :
    ab (RamanujanSelberg.blockScalarDiagonal N (archimedeanScalarIdele k ht) * x) = ab x * (|t| ^ N) ^ (2 * Fintype.card (InfinitePlace k)) := by
  unfold ab
  have e1 : (fun w => localAbsDet (RamanujanSelberg.blockScalarDiagonal N (archimedeanScalarIdele k ht) * x) w) = fun w => localAbsDet x w := funext (avf_dia_zinf_mul ht x)
  simp only [e1, ArtinGaloisProofs.SliceMinorEstimates.complexComponent_mul₂, Matrix.det_mul, norm_mul, mul_pow, Finset.prod_mul_distrib, norm_det_cI_dia_zinf ht,
    Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, mul_comm 2]
  ring

theorem ab_pos {N : ℕ} (x : RamanujanSelberg.G k N) : 0 < ab x := by
  unfold ab
  refine mul_pos ?_ (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 ?_) 2)
  · obtain ⟨s, hs⟩ : ∃ s : Finset (RamanujanSelberg.Pl k), Function.mulSupport (localAbsDet x) ⊆ s := ⟨(hasFiniteMulSupport_localAbsDet x).toFinset, fun w hw => (Set.Finite.mem_toFinset _).2 hw⟩
    rw [finprod_eq_prod_of_mulSupport_subset _ hs]
    refine Finset.prod_pos fun w _ => norm_pos_iff.2 ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (cpt w x).isUnit).ne_zero
  · rw [ArtinGaloisProofs.SliceMinorEstimates.complexComponent_eq_map_adeleToComplexHom]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.GeneralLinearGroup.map (ArtinGaloisProofs.SliceMinorEstimates.adeleToComplexHom w) x).isUnit).ne_zero

theorem cenMove_holds : CenMove := by
  intro hH k _ _ k' L K _ _ hS T gc hB g n O hn Tw hN i τ φ hφ x hx
  obtain ⟨f, ⟨hf, hm⟩, hφf⟩ := hφ
  have hne : φ ≠ 0 := fun h => hx (by rw [h]; rfl)
  obtain ⟨⟨hc, -⟩, -⟩ := ArtinGaloisProofs.F8B_cen.cen_main hf hm.1.2.2.1 hφf hne
  set r := Fintype.card (InfinitePlace k)
  have hr : 0 < r := Fintype.card_pos
  have hax := ab_pos x
  set m : ℕ := (2 * n + 1) * (2 * r) with hm'
  have hmpos : 0 < m := by positivity
  set t : ℝ := (3 / 2 / ab x) ^ ((1 : ℝ) / m) with ht'
  have htpos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht0 : t ≠ 0 := htpos.ne'
  obtain ⟨c, hcz⟩ := hc.cen (archimedeanScalarIdele k ht0)
  have hc0 : c ≠ 0 := by
    intro h0
    apply hx
    have := hcz ((RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (archimedeanScalarIdele k ht0))⁻¹ * x)
    rw [mul_inv_cancel_left, h0, zero_mul] at this
    exact this
  refine ⟨RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (archimedeanScalarIdele k ht0) * x, by rw [hcz x]; exact mul_ne_zero hc0 hx, ?_⟩
  have key : ab (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (archimedeanScalarIdele k ht0) * x) = 3 / 2 := by
    rw [ab_dia_zinf_mul ht0, abs_of_pos htpos, ← pow_mul]
    have : t ^ ((2 * n + 1) * (2 * r)) = 3 / 2 / ab x := by
      rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [show (1 : ℝ) / m * (((2 * n + 1) * (2 * r) : ℕ) : ℝ) = 1 by rw [← hm']; field_simp]
      exact Real.rpow_one _
    rw [this]
    field_simp
  rw [key]
  norm_num

end ArtinGaloisProofs.MeanTestArchimedean
