import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocalEmbedding
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem fs_mul_prop {p : Prop} (f : p → ℂ) (c : ℂ) : ∑ᶠ i, c * f i = c * ∑ᶠ i, f i := by
  rw [finsum_eq_dif, finsum_eq_dif]; split_ifs <;> simp

theorem fs_mul {α : Type _} (f : α → ℂ) (c : ℂ) : ∑ᶠ i, c * f i = c * ∑ᶠ i, f i := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hf : (Function.support f).Finite
  · exact (mul_finsum f c).symm
  · have e : Function.support (fun i => c * f i) = Function.support f := by
      ext i; simp [hc]
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (by rwa [e]), mul_zero]

theorem hecke_smul (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) (c : ℂ) (φ : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v t (c • φ) = c • RamanujanSelberg.hecke v t φ := by
  funext g
  simp only [RamanujanSelberg.hecke, Pi.smul_apply, smul_eq_mul, fs_mul_prop, fs_mul]

theorem foldr_smul (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) (c : ℂ) (w : RamanujanSelberg.G k r → ℂ) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (c • w) = c • l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) w := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.foldr_cons, ih, hecke_smul]

theorem whittakerCoeff_smul₄ (Z : Fix k r) (c : ℂ) (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : Z.WhittakerCoefficientAt (c • w) g = c * Z.WhittakerCoefficientAt w g := by
  simp only [Fix.WhittakerCoefficientAt, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem isWhittakerSpectralMeasure_smul (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (ν : Measure (Dat k)) (d : Dat k → ℂ)
    (c : ℂ) (hc : ‖c‖ = 1) (h : Z.IsWhittakerSpectralMeasure Sg w ν d) : Z.IsWhittakerSpectralMeasure Sg (c • w) ν (c • d) := by
  obtain ⟨hfin, hmeas, hb, hae, hl⟩ := h
  refine ⟨hfin, hmeas.const_smul c, fun x => ?_, hae, fun l hl' => ⟨(hl l hl').1, ?_⟩⟩
  · simpa [norm_mul, hc] using hb x
  · rw [foldr_smul, whittakerCoeff_smul₄, ← (hl l hl').2, ← integral_const_mul]
    congr 1; funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem P_right (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (j g : RamanujanSelberg.G k r) :
    Z.P f (g * j) = Z.P (fun z => f (z * j)) g := by
  simp only [Fix.P, mul_assoc]

end ArtinGaloisProofs.SpectralMeasureRelations
