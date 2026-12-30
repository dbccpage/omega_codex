import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerCoefficientLinear
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RieszContinuousBounded
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def IsContinuousBounded₂ {X : Type} [TopologicalSpace X] (φ : X → ℂ) : Prop := Continuous φ ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C

theorem isContinuousBounded_zero {X : Type} [TopologicalSpace X] : IsContinuousBounded₂ (0 : X → ℂ) :=
  ⟨continuous_const, 0, fun x => by simp⟩

theorem isContinuousBounded_add {X : Type} [TopologicalSpace X] {φ ψ : X → ℂ} (h1 : IsContinuousBounded₂ φ) (h2 : IsContinuousBounded₂ ψ) : IsContinuousBounded₂ (φ + ψ) := by
  obtain ⟨A, hA⟩ := h1.2; obtain ⟨B, hB⟩ := h2.2
  exact ⟨h1.1.add h2.1, A + B, fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

theorem isContinuousBounded_smul {X : Type} [TopologicalSpace X] {φ : X → ℂ} (a : ℂ) (h1 : IsContinuousBounded₂ φ) : IsContinuousBounded₂ (a • φ) := by
  obtain ⟨A, hA⟩ := h1.2
  refine ⟨continuous_const.mul h1.1, ‖a‖ * A, fun x => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

theorem isContinuousBounded_sub {X : Type} [TopologicalSpace X] {φ ψ : X → ℂ} (h1 : IsContinuousBounded₂ φ) (h2 : IsContinuousBounded₂ ψ) : IsContinuousBounded₂ (φ - ψ) := by
  have := isContinuousBounded_add h1 (isContinuousBounded_smul (-1) h2)
  convert this using 1; funext x; simp [sub_eq_add_neg]

theorem isContinuousBounded_sum {X ι : Type} [TopologicalSpace X] (s : Finset ι) (φs : ι → X → ℂ) (h : ∀ j ∈ s, IsContinuousBounded₂ (φs j)) :
    IsContinuousBounded₂ (∑ j ∈ s, φs j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isContinuousBounded_zero (X := X))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isContinuousBounded_add (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isContinuousBounded_of_mem_formSpace {F : Type} [Field F] [NumberField F] {n : ℕ} (f φ : RamanujanSelberg.G F n → ℂ) (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) : IsContinuousBounded₂ φ := by
  unfold ArtinGalois.Aut.SatakeSpan at h
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨hx.2.1.cont, hx.2.1.bdd⟩
  | zero => exact isContinuousBounded_zero
  | add x y _ _ hx hy => exact isContinuousBounded_add hx hy
  | smul a x _ hx => exact isContinuousBounded_smul a hx

theorem continuousBounded_of_inSp {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    {τ : ArtinGalois.PW.Mem Tw i} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} (h : IsVectorOfMember τ φ) : IsContinuousBounded₂ φ := by
  obtain ⟨f, -, hf⟩ := h; exact isContinuousBounded_of_mem_formSpace f φ hf

section pet
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}

theorem intOn (hV : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) {φ ψ : RamanujanSelberg.G k N → ℂ} (hφ : IsContinuousBounded₂ φ) (hψ : IsContinuousBounded₂ ψ) :
    IntegrableOn (fun x => φ x * conj (ψ x)) ((g.Z N).D ∩ determinantSlab₂) (g.Z N).μ := by
  obtain ⟨A, hA⟩ := hφ.2; obtain ⟨B, hB⟩ := hψ.2
  refine Measure.integrableOn_of_bounded (M := A * B) hV.ne ?_ ?_
  · exact (hφ.1.mul (Complex.continuous_conj.comp hψ.1)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x))

theorem petersson_sum_left (hV : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) {ι : Type} (s : Finset ι) (φs : ι → RamanujanSelberg.G k N → ℂ)
    (h : ∀ j ∈ s, IsContinuousBounded₂ (φs j)) {χ : RamanujanSelberg.G k N → ℂ} (hχ : IsContinuousBounded₂ χ) :
    peterssonProduct g (∑ j ∈ s, φs j) χ = ∑ j ∈ s, peterssonProduct g (φs j) χ := by
  unfold peterssonProduct
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact integral_finset_sum s fun j hj => intOn g hV (h j hj) hχ

theorem petersson_sum_right (hV : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) {ι : Type} (s : Finset ι) (ψs : ι → RamanujanSelberg.G k N → ℂ)
    (h : ∀ j ∈ s, IsContinuousBounded₂ (ψs j)) {χ : RamanujanSelberg.G k N → ℂ} (hχ : IsContinuousBounded₂ χ) :
    peterssonProduct g χ (∑ j ∈ s, ψs j) = ∑ j ∈ s, peterssonProduct g χ (ψs j) := by
  unfold peterssonProduct
  simp only [Finset.sum_apply, map_sum, Finset.mul_sum]
  exact integral_finset_sum s fun j hj => intOn g hV hχ (h j hj)

theorem petersson_smul_left₂ (a : ℂ) (φ χ : RamanujanSelberg.G k N → ℂ) : peterssonProduct g (a • φ) χ = a * peterssonProduct g φ χ := by
  unfold peterssonProduct
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul a _

theorem petersson_add_left₂ (hV : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) {φ ψ χ : RamanujanSelberg.G k N → ℂ} (h1 : IsContinuousBounded₂ φ) (h2 : IsContinuousBounded₂ ψ)
    (hχ : IsContinuousBounded₂ χ) : peterssonProduct g (φ + ψ) χ = peterssonProduct g φ χ + peterssonProduct g ψ χ := by
  unfold peterssonProduct
  simp only [Pi.add_apply, add_mul]
  exact integral_add (intOn g hV h1 hχ) (intOn g hV h2 hχ)

theorem petersson_zero_left (χ : RamanujanSelberg.G k N → ℂ) : peterssonProduct g 0 χ = 0 := by
  unfold peterssonProduct; simp
end pet

section wc
variable {k : Fld} [NumberField k] {r : ℕ} (Z : Fix k r)

theorem integrableOn_whittakerIntegrand {w : RamanujanSelberg.G k r → ℂ} (hw : IsContinuousBounded₂ w) (x : RamanujanSelberg.G k r) :
    IntegrableOn (fun u : AdelicUpperUnipotent k r => w (u.1 * x) * (Z.χ u.1 : ℂ)⁻¹) Z.DU Z.μU := by
  obtain ⟨C, hC⟩ := hw.2
  refine Measure.integrableOn_of_bounded (M := C) (by rw [Z.one]; exact ENNReal.one_ne_top) ?_ ?_
  · refine (Continuous.mul (hw.1.comp (continuous_subtype_val.mul continuous_const)) ?_).aestronglyMeasurable
    exact (ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont Z).inv₀ fun v => by
      intro h; have := ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm Z v.1; rw [h, norm_zero] at this; exact zero_ne_one this
  · refine Filter.Eventually.of_forall fun v => ?_
    rw [norm_mul, norm_inv, ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm, inv_one, mul_one]; exact hC _

theorem whittakerCoeff_sub {w₁ w₂ : RamanujanSelberg.G k r → ℂ} (h1 : IsContinuousBounded₂ w₁) (h2 : IsContinuousBounded₂ w₂) (x : RamanujanSelberg.G k r) :
    Z.WhittakerCoefficientAt (w₁ - w₂) x = Z.WhittakerCoefficientAt w₁ x - Z.WhittakerCoefficientAt w₂ x := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub (integrableOn_whittakerIntegrand Z h1 x) (integrableOn_whittakerIntegrand Z h2 x)

theorem whittakerCoeff_smul₂ (a : ℂ) (w : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r) : Z.WhittakerCoefficientAt (a • w) x = a * Z.WhittakerCoefficientAt w x := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul a _

theorem whittakerCoeff_zero (x : RamanujanSelberg.G k r) : Z.WhittakerCoefficientAt 0 x = 0 := by
  unfold Fix.WhittakerCoefficientAt; simp
end wc
end ArtinGaloisProofs.RieszContinuousBounded
