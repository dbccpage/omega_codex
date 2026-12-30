import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.SpectralRepresentationKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation

section ext
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

theorem boundedMeasurable_memLp_two {φ : Y → ℂ} (hφ : IsBoundedMeasurable₃ φ) : MemLp φ 2 ν := by
  obtain ⟨hm, C, hC⟩ := hφ
  exact MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)

theorem Lv_eq_of_BM {φ : Y → ℂ} (hφ : IsBoundedMeasurable₃ φ) : SquareIntegrableClass ν φ = (boundedMeasurable_memLp_two (ν := ν) hφ).toLp φ := by
  unfold SquareIntegrableClass; rw [dif_pos (boundedMeasurable_memLp_two hφ)]

theorem l2Class_add {φ ψ : Y → ℂ} (hφ : IsBoundedMeasurable₃ φ) (hψ : IsBoundedMeasurable₃ ψ) : SquareIntegrableClass ν (φ + ψ) = SquareIntegrableClass ν φ + SquareIntegrableClass ν ψ := by
  rw [Lv_eq_of_BM hφ, Lv_eq_of_BM hψ, Lv_eq_of_BM (boundedMeasurable_add hφ hψ), MemLp.toLp_add]

theorem l2Class_smul (c : ℂ) {φ : Y → ℂ} (hφ : IsBoundedMeasurable₃ φ) : SquareIntegrableClass ν (c • φ) = c • SquareIntegrableClass ν φ := by
  rw [Lv_eq_of_BM hφ, Lv_eq_of_BM (boundedMeasurable_smul c hφ), MemLp.toLp_const_smul]

theorem norm_l2Class_sq {φ : Y → ℂ} (hφ : IsBoundedMeasurable₃ φ) : ‖SquareIntegrableClass ν φ‖ ^ 2 = ∫ y, ‖φ y‖ ^ 2 ∂ν := by
  rw [Lv_eq_of_BM hφ, @norm_sq_eq_re_inner ℂ, inner_toLp]
  have : ∫ y, star (φ y) * φ y ∂ν = ((∫ y, ‖φ y‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    rfl
  rw [this]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

def BoundedBorelClasses (ν : Measure Y) [IsFiniteMeasure ν] : Submodule ℂ (Lp ℂ 2 ν) where
  carrier := {f | ∃ φ, IsBoundedMeasurable₃ φ ∧ f = SquareIntegrableClass ν φ}
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ + ψ, boundedMeasurable_add hφ hψ, (l2Class_add hφ hψ).symm⟩
  zero_mem' := ⟨0, ⟨measurable_const, 0, fun _ => by simp⟩, by
    rw [Lv_eq_of_BM (φ := (0 : Y → ℂ)) ⟨measurable_const, 0, fun _ => by simp⟩]; exact (MemLp.toLp_zero _).symm⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    exact ⟨c • φ, boundedMeasurable_smul c hφ, (l2Class_smul c hφ).symm⟩

theorem denseRange_boundedBorel_subtypeL : DenseRange ((BoundedBorelClasses ν).subtypeL : BoundedBorelClasses ν → Lp ℂ 2 ν) := by
  have hd := Lp.simpleFunc.dense (E := ℂ) (μ := ν) (p := 2) ENNReal.ofNat_ne_top
  refine Dense.mono ?_ hd
  intro f hf
  set g : Lp.simpleFunc ℂ 2 ν := ⟨f, hf⟩
  set s := Lp.simpleFunc.toSimpleFunc g
  have hs : IsBoundedMeasurable₃ (s : Y → ℂ) := ⟨s.measurable, (s.exists_forall_norm_le).choose, (s.exists_forall_norm_le).choose_spec⟩
  refine ⟨⟨f, s, hs, ?_⟩, rfl⟩
  rw [Lv_eq_of_BM hs]
  have e := Lp.simpleFunc.toLp_toSimpleFunc g
  have e2 := congrArg (fun x : Lp.simpleFunc ℂ 2 ν => (x : Lp ℂ 2 ν)) e
  simp only [Lp.simpleFunc.toLp_eq_toLp] at e2
  exact e2.symm
end ext

theorem kjExt : IsometryExtendsToL2 := by
  intro Y _ ν _ H _ _ _ V hadd hsmul hnorm
  have hwd : ∀ φ ψ, IsBoundedMeasurable₃ φ → IsBoundedMeasurable₃ ψ → SquareIntegrableClass ν φ = SquareIntegrableClass ν ψ → V φ = V ψ := by
    intro φ ψ hφ hψ h
    have hae : φ =ᵐ[ν] ψ := by
      rw [Lv_eq_of_BM hφ, Lv_eq_of_BM hψ] at h
      exact (MemLp.toLp_eq_toLp_iff _ _).1 h
    have hb : IsBoundedMeasurable₃ (φ + (-1 : ℂ) • ψ) := boundedMeasurable_add hφ (boundedMeasurable_smul _ hψ)
    have e := hnorm _ hb
    have e0 : ∫ y, ‖(φ + (-1 : ℂ) • ψ) y‖ ^ 2 ∂ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with y hy
      simp [hy]
    rw [e0, hadd _ _ hφ (boundedMeasurable_smul _ hψ), hsmul _ _ hψ, sq_eq_zero_iff, norm_eq_zero, neg_one_smul, ← sub_eq_add_neg,
      sub_eq_zero] at e
    exact e
  set S := BoundedBorelClasses ν
  have hrep : ∀ s : S, ∃ φ, IsBoundedMeasurable₃ φ ∧ (s : Lp ℂ 2 ν) = SquareIntegrableClass ν φ := fun s => s.2
  let rep : S → (Y → ℂ) := fun s => (hrep s).choose
  have hrep1 : ∀ s : S, IsBoundedMeasurable₃ (rep s) := fun s => (hrep s).choose_spec.1
  have hrep2 : ∀ s : S, (s : Lp ℂ 2 ν) = SquareIntegrableClass ν (rep s) := fun s => (hrep s).choose_spec.2
  let L : S →ₗ[ℂ] H :=
    { toFun := fun s => V (rep s)
      map_add' := fun s t => by
        rw [← hadd _ _ (hrep1 s) (hrep1 t)]
        refine hwd _ _ (hrep1 _) (boundedMeasurable_add (hrep1 s) (hrep1 t)) ?_
        rw [← hrep2, l2Class_add (hrep1 s) (hrep1 t), ← hrep2, ← hrep2]; rfl
      map_smul' := fun c s => by
        rw [RingHom.id_apply, ← hsmul _ _ (hrep1 s)]
        refine hwd _ _ (hrep1 _) (boundedMeasurable_smul c (hrep1 s)) ?_
        rw [← hrep2, l2Class_smul c (hrep1 s), ← hrep2]; rfl }
  have hLn : ∀ s, ‖L s‖ = ‖s‖ := by
    intro s
    have e1 := hnorm _ (hrep1 s)
    have e2 := norm_l2Class_sq (ν := ν) (hrep1 s)
    rw [← hrep2] at e2
    have : ‖L s‖ ^ 2 = ‖s‖ ^ 2 := by
      show ‖V (rep s)‖ ^ 2 = ‖(s : Lp ℂ 2 ν)‖ ^ 2
      rw [e1, e2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  let Lc : S →L[ℂ] H := L.mkContinuous 1 (fun s => by rw [hLn, one_mul])
  have hui : IsUniformInducing ((BoundedBorelClasses ν).subtypeL : BoundedBorelClasses ν → Lp ℂ 2 ν) := isUniformEmbedding_subtype_val.isUniformInducing
  set U := Lc.extend (BoundedBorelClasses ν).subtypeL with hUdef
  have hUe : ∀ s : S, U s = L s := fun s => by
    have := ContinuousLinearMap.extend_eq Lc denseRange_boundedBorel_subtypeL hui s
    simpa [Lc] using this
  refine ⟨U, fun f => ?_, fun φ hφ => ?_⟩
  · refine denseRange_boundedBorel_subtypeL.induction_on f (isClosed_eq (continuous_norm.comp U.continuous) continuous_norm) fun s => ?_
    rw [show (BoundedBorelClasses ν).subtypeL s = (s : Lp ℂ 2 ν) from rfl, hUe s, hLn]
    rfl
  · have hm : SquareIntegrableClass ν φ ∈ S := ⟨φ, hφ, rfl⟩
    rw [show SquareIntegrableClass ν φ = ((⟨SquareIntegrableClass ν φ, hm⟩ : S) : Lp ℂ 2 ν) from rfl, hUe]
    show V (rep ⟨SquareIntegrableClass ν φ, hm⟩) = V φ
    exact hwd _ _ (hrep1 _) hφ (hrep2 _).symm

end ArtinGaloisProofs.SpectralDisintegrationKey
