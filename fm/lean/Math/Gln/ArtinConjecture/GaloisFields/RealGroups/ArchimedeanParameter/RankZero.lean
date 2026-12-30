import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
open NumberField NumberField.InfinitePlace.Completion
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanParameterExistence

theorem generalLinear_zero_eq_one {𝕜 : Type} [RCLike 𝕜] (g : GL (Fin 0) 𝕜) : g = 1 :=
  Units.ext (Matrix.ext fun i => Fin.elim0 i)

theorem const_one_mem_principalSeries {𝕜 : Type} [RCLike 𝕜] (χ : Fin 0 → 𝕜 → ℂ) : (fun _ => (1 : ℂ)) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite χ := by
  refine ⟨⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, ?_, fun b g _ => by simp⟩
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite
  refine FiniteDimensional.span_of_finite ℂ (Set.Subsingleton.finite ?_)
  rintro _ ⟨k1, -, rfl⟩ _ ⟨k2, -, rfl⟩
  rw [generalLinear_zero_eq_one k1, generalLinear_zero_eq_one k2]

theorem maps_rank_zero_of_ne_zero {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 0) 𝕜 →* H)
    {P : Submodule ℂ (GL (Fin 0) 𝕜 → ℂ)} (hP : (fun _ => (1 : ℂ)) ∈ P) {V : Submodule ℂ (H → ℂ)}
    {φ : H → ℂ} (hφ : φ ∈ V) (h0 : φ ≠ 0) : AutomorphicRepresentationsGL.Maps j P V := by
  refine ⟨LinearMap.smulRight (LinearMap.proj (R := ℂ) (φ := fun _ : GL (Fin 0) 𝕜 => ℂ) 1) φ,
    fun f _ => ⟨V.smul_mem _ hφ, fun k _ => ?_, fun X g => ?_⟩, _, hP, ?_⟩
  · rw [generalLinear_zero_eq_one k, map_one]
    funext x
    simp [SymplecticTransfer.rt]
  · have e1 : (fun t : ℝ => (LinearMap.smulRight (LinearMap.proj (R := ℂ) (φ := fun _ : GL (Fin 0) 𝕜 => ℂ) 1) φ) f
        (g * j (AutomorphicRepresentationsGL.matrixExpGL X t))) = fun _ => f 1 * φ g := funext fun t => by
      rw [generalLinear_zero_eq_one (AutomorphicRepresentationsGL.matrixExpGL X t), map_one, mul_one]
      simp
    have e2 : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f 1 = 0 := by
      unfold AutomorphicRepresentationsGL.lieDerivativeAlong
      have : (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL X t))) = fun _ => f 1 := funext fun t => by
        rw [generalLinear_zero_eq_one (AutomorphicRepresentationsGL.matrixExpGL X t), map_one, mul_one]
      rw [this, deriv_const]
    rw [e1]
    simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, e2, zero_smul, Pi.zero_apply]
    exact hasDerivAt_const _ _
  · simpa using h0

variable {F : Type} [Field F] [NumberField F]

theorem cuspForm_mem_span_rank_zero {φ : RamanujanSelberg.G F 0 → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hs, hc, Filter.Eventually.of_forall fun _ _ h => h⟩

theorem exists_complexParameter_rank_zero {φ : RamanujanSelberg.G F 0 → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (w : InfinitePlace F)
    (hw : w.IsComplex) : ∃ P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P := by
  refine ⟨_, Fin.elim0, fun i => i.elim0, rfl, maps_rank_zero_of_ne_zero _ (Submodule.subset_span (const_one_mem_principalSeries _))
    (cuspForm_mem_span_rank_zero hc hs) hc.ne⟩

theorem exists_realParameter_rank_zero {φ : RamanujanSelberg.G F 0 → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (w : InfinitePlace F)
    (hw : w.IsReal) : ∃ P, ArtinGalois.Aut.HasRealLocalParameter w hw φ P := by
  let β : SymplecticTransfer.Blocks 0 := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hm : (fun _ => (1 : ℂ)) ∈ AutomorphicRepresentationsGL.realStandardModule β (Fin.elim0 : Fin 0 → SymmetricPowerDeduction.RI × ℝ) (Fin.elim0 : Fin 0 → ℕ) := by
    unfold AutomorphicRepresentationsGL.realStandardModule
    exact Submodule.subset_span ⟨const_one_mem_principalSeries _, fun a => a.elim0⟩
  exact ⟨_, β, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, rfl,
    maps_rank_zero_of_ne_zero _ hm (cuspForm_mem_span_rank_zero hc hs) hc.ne⟩

end ArtinGaloisProofs.ArchimedeanParameterExistence
