import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.HeckeCalculus
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
noncomputable section
namespace ArtinSoluble.X.Fr
open NumberField MeasureTheory Filter ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open scoped Classical
open ArtinSoluble.X.Fr.SphericalSpectralMeasure

theorem heckeSpectrumOfSatake_holds : ArtinGalois.BaseChangeLemmaOfInputs.HeckeSpectrumOfSatake := by
  intro hS _ k _ _ _ r Z hr Sg w w' hw hw'
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨H, _, _, _, ⟨M⟩⟩ := exists_model Z Sg
  obtain ⟨C, hB, hC, -, e⟩ := M.calculus hS hr
  refine ⟨?_, fun ν d ν' d' h h' F hF => isMixedSpectralMeasure_uniq h h' hF, fun ν h => ?_, fun ν d ν' d' h h' F hF => ?_,
    fun w₁ a ν d ν₁ d₁ ν₂ d₂ hw₁ h h₁ h₂ F hF => ?_⟩
  · obtain ⟨ν, d, h, le, -⟩ := M.exists_mixedSpectralMeasure hC hB ⟨w, hw⟩ ⟨w', hw'⟩
    exact ⟨ν, d, h, by rwa [M.enorm_ι, M.enorm_ι] at le⟩
  · exact ⟨h.1, measurable_const, fun _ => norm_one.le, M.ae_mem_box_of_isSp ⟨w, hw⟩ h,
      fun l l' hl => by simpa only [Pi.one_apply, mul_one] using (h.2.2 l l' hl).2⟩
  · rw [isMixedSpectralMeasure_uniq h (isMixedSpectralMeasure_symm h') hF]
    simp only [RCLike.star_def, ← integral_conj, map_mul, Complex.conj_conj]
  · lift w to V Z Sg using hw
    lift w' to V Z Sg using hw'
    lift w₁ to V Z Sg using hw₁
    rw [e w w' ν d F h hF, e w₁ w' ν₁ d₁ F h₁ hF, e (a • w + w₁) w' ν₂ d₂ F h₂ hF, M.ι.map_add, M.ι.map_smul,
      (C.Φ F).map_add, (C.Φ F).map_smul, inner_add_right, inner_smul_right]

theorem heckeSpectralMeasureExists_holds : ArtinGalois.BaseChangeLemmaOfInputs.SpectralMeasureExistsReduction := by
  intro _ hS _ k _ _ _ r Z hr Sg w h₁ h₂ h₃ h₄
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨H, _, _, _, ⟨M⟩⟩ := exists_model Z Sg
  obtain ⟨C, hB, hC, -⟩ := M.calculus' hS
  lift w to V Z Sg using (⟨h₁, h₂, h₃, h₄⟩ : Z.L2 Sg w)
  refine ⟨C.μ (M.ι w), C.fin _, (hB _).mono fun x hx => ⟨hx.1, fun v hv => ?_⟩, fun l l' hl =>
    ⟨sep_words.integrable (hB _) (Submodule.subset_span ⟨l, l', hl, rfl⟩), ?_⟩⟩
  · obtain ⟨t, a, b⟩ := hx.2 v hv
    exact ⟨t, fun i => ann_ne (a i), b⟩
  · simpa only [mul_one] using M.moment hC hB (w := w) (w' := w) (d := fun _ => 1) (hB (M.ι w))
      (fun m hm => by simpa only [mul_one] using C.integral_eq hm _) l l' hl

end ArtinSoluble.X.Fr
