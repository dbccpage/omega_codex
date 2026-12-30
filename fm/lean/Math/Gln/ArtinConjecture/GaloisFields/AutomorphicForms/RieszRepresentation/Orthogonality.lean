import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RieszRepresentation.ContinuousBounded
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RieszContinuousBounded
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem whittakerCoeff_add₂ {k : Fld} [NumberField k] {r : ℕ} (Z : Fix k r) {w₁ w₂ : RamanujanSelberg.G k r → ℂ} (h1 : IsContinuousBounded₂ w₁) (h2 : IsContinuousBounded₂ w₂)
    (x : RamanujanSelberg.G k r) : Z.WhittakerCoefficientAt (w₁ + w₂) x = Z.WhittakerCoefficientAt w₁ x + Z.WhittakerCoefficientAt w₂ x := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Pi.add_apply, add_mul]
  exact integral_add (integrableOn_whittakerIntegrand Z h1 x) (integrableOn_whittakerIntegrand Z h2 x)

theorem whittakerCoeff_sum_smul {k : Fld} [NumberField k] {r : ℕ} (Z : Fix k r) {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (φs : ι → RamanujanSelberg.G k r → ℂ) (h : ∀ j ∈ s, IsContinuousBounded₂ (φs j)) (x : RamanujanSelberg.G k r) :
    Z.WhittakerCoefficientAt (∑ j ∈ s, a j • φs j) x = ∑ j ∈ s, a j * Z.WhittakerCoefficientAt (φs j) x := by
  induction s using Finset.induction_on with
  | empty => simpa using whittakerCoeff_zero Z x
  | insert b s hb ih =>
    have hs : ∀ j ∈ s, IsContinuousBounded₂ (φs j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hbc : IsContinuousBounded₂ (φs b) := h b (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      whittakerCoeff_add₂ Z (isContinuousBounded_smul _ hbc) (isContinuousBounded_sum s _ fun j hj => isContinuousBounded_smul _ (hs j hj)), whittakerCoeff_smul₂, ih hs]

theorem petersson_sum_smul_left {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}
    (hV : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) {m : ℕ} (a : Fin m → ℂ) (φs : Fin m → RamanujanSelberg.G k N → ℂ)
    (h : ∀ j, IsContinuousBounded₂ (φs j)) {χ : RamanujanSelberg.G k N → ℂ} (hχ : IsContinuousBounded₂ χ) :
    peterssonProduct g (∑ j, a j • φs j) χ = ∑ j, a j * peterssonProduct g (φs j) χ := by
  rw [petersson_sum_left g hV _ _ (fun j _ => isContinuousBounded_smul _ (h j)) hχ]
  exact Finset.sum_congr rfl fun j _ => petersson_smul_left₂ g _ _ _

section core
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
  {Tw : Tower2 k}

theorem inSp_sub_sum_smul {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i}
    (hcl : ∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))
    {φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ} (h0 : IsVectorOfMember τ φ₀) {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (φs : ι → RamanujanSelberg.G k (2 * n + 1) → ℂ) (h : ∀ j ∈ s, IsVectorOfMember τ (φs j)) : IsVectorOfMember τ (φ₀ - ∑ j ∈ s, a j • φs j) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert b s hb ih =>
    rw [Finset.sum_insert hb,
      show φ₀ - (a b • φs b + ∑ j ∈ s, a j • φs j) = (φ₀ - ∑ j ∈ s, a j • φs j) - a b • φs b by abel]
    exact hcl _ _ _ (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (h b (Finset.mem_insert_self _ _))

theorem trK_of {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {E₀ : Finset (places k).V} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    (h1 : IsVectorOfMember τ φ) (h2 : IsKFiniteUnramifiedOff E₀ φ) : TrK τ φ :=
  ⟨φ, 1, h1, h2.1, by funext x; simp⟩

theorem orth_step (S : Sys T Tw n gc g κ O)
    (hV : (g.Z (2 * n + 1)).μ ((g.Z (2 * n + 1)).D ∩ determinantSlab₂) < ⊤)
    (hHO : ∀ (i : ArtinGalois.PW.Fam Tw) (τ τ' : ArtinGalois.PW.Mem Tw i) (ψ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), τ' ≠ τ → IsVectorOfMember τ' ψ →
      IsVectorOfMember τ φ → peterssonProduct g ψ φ = 0)
    {i : ArtinGalois.PW.Fam Tw} (ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ) (hψ : ∀ τ, IsVectorOfMember τ (ψ τ))
    (hθ : ∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (hφ : IsVectorOfMember τ φ) : peterssonProduct g (g.θ (S.Φ i 0)) φ = peterssonProduct g (ψ τ) φ := by
  haveI : Fintype (ArtinGalois.PW.Mem Tw i) := Fintype.ofFinite _
  have e : g.θ (S.Φ i 0) = ∑ τ', ψ τ' := by
    funext x; rw [hθ x, finsum_eq_sum_of_fintype, Finset.sum_apply]
  rw [e, petersson_sum_left g hV _ _ (fun j _ => continuousBounded_of_inSp (hψ j)) (continuousBounded_of_inSp hφ)]
  rw [Finset.sum_eq_single τ]
  · intro b _ hb; exact hHO i τ b (ψ b) φ hb (hψ b) hφ
  · intro h; exact absurd (Finset.mem_univ τ) h
end core
end ArtinGaloisProofs.RieszContinuousBounded
