import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.RightTestFunction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

lemma key_step2 {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (hr : 0 < r)
    (hKey : Key) (hAF3 : EigenfunctionInfiniteCenterAlt) (hRI : Z.μ.IsMulRightInvariant) (Sg : Finset (RamanujanSelberg.Pl k)) (p : InfinitePlace k)
    (cj : Bool) (u : ℂ) (e : Dat k → ℂ) (he : Measurable e)
    (hprod : ∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = ∏ i, ((formInfinitesimalCharacter (S.f i) (if cj then ComplexEmbedding.conjugate p.embedding
      else p.embedding)).map (u - ·)).prod)
    (F : Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) (A : ℝ) (hFA : ∀ x, F x ≠ 0 → (∃ S, IsDatumOfIsobaricSum Sg r S x) ∧ ‖e x‖ ≤ A)
    (α α' : RamanujanSelberg.G k r → ℂ) (hα : IsAdelicTestFunction₂ Sg α) (hα' : IsAdelicTestFunction₂ Sg α')
    (w w' : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w) (hw' : Z.L2 Sg w') (hcw : HasContinuousRightDerivatives r w) (ν₀ ν₁ : Measure (Dat k))
    (d₀ d₁ : Dat k → ℂ) (h0 : Z.IsMixedSpectralMeasure Sg (Z.R α (Z.R α' (cap p cj u w))) w' ν₀ d₀)
    (h1 : Z.IsMixedSpectralMeasure Sg (Z.R α (Z.R α' w)) w' ν₁ d₁) :
    ∫ x, F x * d₀ x ∂ν₀ = ∫ x, F x * e x * d₁ x ∂ν₁ := by
  have hβ₁ : IsAdelicTestFunction₂ Sg (conv Z α (ev (transposedCapelliWords p cj u) α')) := testFunction_convolution Z hα (rightTestFunction_evalWords hα' _)
  have hβ₂ : IsAdelicTestFunction₂ Sg (conv Z α α') := testFunction_convolution Z hα (of_testF hα')
  have hsc := sc_ev α' ⟨hα'.1, hα'.2.2.1⟩ (transposedCapelliWords (r := r) p cj u)
  have hR1 : ∀ f, HasContinuousRightDerivatives r f → Z.R (conv Z α (ev (transposedCapelliWords p cj u) α')) f = Z.R α (Z.R α' (cap p cj u f)) := by
    intro f hf
    rw [← conv_eq Z α _ f (continuous_of_Smo hα.1) hα.2.2.1 (continuous_of_Smo hsc.1) hsc.2 (hf [] (Nat.zero_le _)).1,
      (convolution_capelli_integration_by_parts Z hRI α' ⟨hα'.1, hα'.2.2.1⟩ p cj u f hf).2]
  have hR2 : ∀ f, Continuous f → Z.R (conv Z α α') f = Z.R α (Z.R α' f) := fun f hf =>
    (conv_eq Z α α' f (continuous_of_Smo hα.1) hα.2.2.1 (continuous_of_Smo hα'.1) hα'.2.2.1 hf).symm
  have hKA := hKey k r Z hr Sg 2 ![fun _ => 1, mA e A] ![conv Z α (ev (transposedCapelliWords p cj u) α'), conv Z α α'] F hF (by
      intro i; fin_cases i
      · exact ⟨⟨measurable_const, 1, fun _ => by simp⟩, hβ₁⟩
      · exact ⟨BM_mA_of_measurable he A, hβ₂⟩) (by
      intro x hx f τ hf hE hf0 hN
      obtain ⟨⟨S, hS⟩, hxA⟩ := hFA x hx
      have hm : mA e A x = -(e x) := by
        unfold mA; simp [Set.indicator_of_mem (show x ∈ {y | ‖e y‖ ≤ A} from hxA)]
      have hcf : HasContinuousRightDerivatives r f := Cr_of_Smo hf.1
      have hfc : Continuous f := continuous_of_Smo hf.1
      have hΩc := (convolution_capelli_integration_by_parts Z hRI α' ⟨hα'.1, hα'.2.2.1⟩ p cj u f hcf).1
      have hβ1f : Z.R (conv Z α (ev (transposedCapelliWords p cj u) α')) f = Z.R (conv Z α α') (cap p cj u f) := by
        rw [hR1 f hcf, hR2 _ hΩc]
      obtain ⟨δ, hδ, hδe⟩ := ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.comp_of ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.convolutionIsTestFunction_holds k r Z hr Sg (conv Z α α')
        (conv Z α (ev (transposedCapelliWords p cj u) α')) (conv Z α α') (star (-(e x))) hβ₂ hβ₁ hβ₂
      have hφ : Continuous (cap p cj u f - e x • f) := hΩc.sub (hfc.const_smul _)
      have hin : (∑ i, (![fun _ => 1, mA e A] : Fin 2 → Dat k → ℂ) i x •
          Z.R ((![conv Z α (ev (transposedCapelliWords p cj u) α'), conv Z α α'] : Fin 2 → RamanujanSelberg.G k r → ℂ) i) f) =
          Z.R (conv Z α α') (cap p cj u f - e x • f) := by
        rw [R_lin Z hβ₂ hΩc hfc (e x), ← hβ1f, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, hm, neg_smul, sub_eq_add_neg]
      rw [hin, Fin.sum_univ_two] at hN
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_smul, hm] at hN
      rw [hδe _ hφ, hprod S x hS] at hN
      exact hAF3 k r Z hr Sg x S f δ p cj u τ hf hE hf0 hS hδ hN)
    w w' ![ν₀, ν₁] ![d₀, d₁] hw hw' (by
      intro i; fin_cases i
      · simpa [hR1 w hcw] using h0
      · simpa [hR2 w hw.1] using h1)
  rw [Fin.sum_univ_two] at hKA
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hKA
  have hpt : (fun x => F x * mA e A x * d₁ x) = fun x => -(F x * e x * d₁ x) := by
    funext x
    by_cases hx : F x = 0
    · simp [hx]
    · have hm : mA e A x = -(e x) := by
        unfold mA; simp [Set.indicator_of_mem (show x ∈ {y | ‖e y‖ ≤ A} from (hFA x hx).2)]
      rw [hm]; ring
  rw [hpt, integral_neg] at hKA
  linear_combination hKA

end ArtinGaloisProofs.CapelliSmoothing
