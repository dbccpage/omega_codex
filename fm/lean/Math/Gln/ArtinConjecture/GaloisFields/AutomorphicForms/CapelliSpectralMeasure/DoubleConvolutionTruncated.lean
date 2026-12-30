import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.DoubleConvolutionMultiplier
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

lemma ident_A2 {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (hr : 0 < r)
    (hKey : Key) (hAF3 : EigenfunctionInfiniteCenterAlt) (hRI : Z.μ.IsMulRightInvariant) (hSp2 : BilinearSpectralMeasure) (hXM : IsobaricDataBorel)
    (Sg : Finset (RamanujanSelberg.Pl k)) (L J₀ : ℕ) (α κ : ℕ → RamanujanSelberg.G k r → ℂ) (hακ : ∀ i, IsAdelicTestFunction₂ Sg (α i) ∧ Z.L2 Sg (κ i))
    (hG : ∀ (v : RamanujanSelberg.G k r → ℂ) (B : ℝ), Good Z Sg J₀ L B v →
      (∃ B' : ℝ, ∀ᶠ i in atTop, Good Z Sg J₀ L B' (Z.R (α i) v)) ∧
      (∀ᶠ i in atTop, ∀ ν d ν' d', Z.IsMixedSpectralMeasure Sg v (κ i) ν d → Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G →
        ∫ x, G x * d' x ∂ν' = ∫ x, G x * d x ∂ν) ∧
      ∀ ν d, Z.IsWhittakerSpectralMeasure Sg v ν d → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ ν' d',
        Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ‖∫ x, G x * d' x ∂ν' - ∫ x, G x * d x ∂ν‖ ≤ ε)
    (hex : ∀ (v : RamanujanSelberg.G k r → ℂ) (B : ℝ), Good Z Sg J₀ L B v → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg v ν d)
    (p : InfinitePlace k) (cj : Bool) (u : ℂ) (w : RamanujanSelberg.G k r → ℂ) (B₀ B₁ : ℝ)
    (hgΩ : Good Z Sg J₀ L B₀ (cap p cj u w)) (hgw : Good Z Sg J₀ L B₁ w) (hcw : HasContinuousRightDerivatives r w)
    (e : Dat k → ℂ) (he : Measurable e)
    (hprod : ∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = ∏ i, ((formInfinitesimalCharacter (S.f i) (if cj then ComplexEmbedding.conjugate p.embedding
      else p.embedding)).map (u - ·)).prod)
    (ν ν' : Measure (Dat k)) (d d' : Dat k → ℂ) (hSMw : Z.IsWhittakerSpectralMeasure Sg w ν d) (hSMΩ : Z.IsWhittakerSpectralMeasure Sg (cap p cj u w) ν' d')
    (F : Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) (A : ℝ) :
    ∫ x, F x * gA Sg r e A x * d' x ∂ν' = ∫ x, F x * gA Sg r e A x * e x * d x ∂ν := by
  have hG0 := bm0 (r := r) hXM Sg he hF A
  have hG1 := bm1 (r := r) hXM Sg he hF A
  have hFA : ∀ x, F x * gA Sg r e A x ≠ 0 → (∃ S, IsDatumOfIsobaricSum Sg r S x) ∧ ‖e x‖ ≤ A := fun x hx =>
    (isX_and_eq_one_of_gA_ne_zero Sg r e A x (right_ne_zero_of_mul hx)).1
  have hM2 : ∀ (m m' : ℕ) (B₀' B₁' : ℝ), Good Z Sg J₀ L B₀' (Z.R (α m) (Z.R (α m') (cap p cj u w))) →
      Good Z Sg J₀ L B₁' (Z.R (α m) (Z.R (α m') w)) → ∀ μ₀ c₀ μ₁ c₁,
      Z.IsWhittakerSpectralMeasure Sg (Z.R (α m) (Z.R (α m') (cap p cj u w))) μ₀ c₀ → Z.IsWhittakerSpectralMeasure Sg (Z.R (α m) (Z.R (α m') w)) μ₁ c₁ →
      ∫ x, F x * gA Sg r e A x * c₀ x ∂μ₀ = ∫ x, F x * gA Sg r e A x * e x * c₁ x ∂μ₁ := by
    intro m m' B₀' B₁' g0 g1 μ₀ c₀ μ₁ c₁ s0 s1
    obtain ⟨⟨B₀'', ev0⟩, br0, ct0⟩ := hG _ _ g0
    obtain ⟨⟨B₁'', ev1⟩, br1, ct1⟩ := hG _ _ g1
    refine sandwich (fun i => Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) (Z.R (α m) (Z.R (α m') (cap p cj u w)))))
      (fun i => Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) (Z.R (α m) (Z.R (α m') w)))) (fun x => F x * gA Sg r e A x)
      (fun x => F x * gA Sg r e A x * e x) _ _ (fun ε hε => ct0 μ₀ c₀ s0 _ hG0 ε hε)
      (fun ε hε => ct1 μ₁ c₁ s1 _ hG1 ε hε) ?_
    filter_upwards [ev0, ev1, br0, br1] with i e0 e1 b0 b1
    obtain ⟨ν₂, c₂, s2⟩ := hex _ _ e0
    obtain ⟨ν₃, c₃, s3⟩ := hex _ _ e1
    obtain ⟨ν₄, c₄, sp4, -⟩ := (hSp2 k r Z hr Sg _ (κ i) (L2_of_InH g0.1) (hακ i).2).1
    obtain ⟨ν₅, c₅, sp5, -⟩ := (hSp2 k r Z hr Sg _ (κ i) (L2_of_InH g1.1) (hακ i).2).1
    refine ⟨ν₂, c₂, ν₃, c₃, s2, s3, ?_⟩
    rw [b0 ν₄ c₄ ν₂ c₂ sp4 s2 _ hG0, b1 ν₅ c₅ ν₃ c₃ sp5 s3 _ hG1]
    exact key_step2 Z hr hKey hAF3 hRI Sg p cj u e he hprod (fun x => F x * gA Sg r e A x) hG0 A hFA (α m) (α m')
      (hακ m).1 (hακ m').1 w (κ i) (L2_of_InH hgw.1) (hακ i).2 hcw ν₄ ν₅ c₄ c₅ sp4 sp5
  have hM1 : ∀ (m' : ℕ) (B₀' B₁' : ℝ), Good Z Sg J₀ L B₀' (Z.R (α m') (cap p cj u w)) →
      Good Z Sg J₀ L B₁' (Z.R (α m') w) → ∀ μ₀ c₀ μ₁ c₁,
      Z.IsWhittakerSpectralMeasure Sg (Z.R (α m') (cap p cj u w)) μ₀ c₀ → Z.IsWhittakerSpectralMeasure Sg (Z.R (α m') w) μ₁ c₁ →
      ∫ x, F x * gA Sg r e A x * c₀ x ∂μ₀ = ∫ x, F x * gA Sg r e A x * e x * c₁ x ∂μ₁ := by
    intro m' B₀' B₁' g0 g1 μ₀ c₀ μ₁ c₁ s0 s1
    obtain ⟨⟨B₀'', ev0⟩, -, ct0⟩ := hG _ _ g0
    obtain ⟨⟨B₁'', ev1⟩, -, ct1⟩ := hG _ _ g1
    refine sandwich (fun m => Z.IsWhittakerSpectralMeasure Sg (Z.R (α m) (Z.R (α m') (cap p cj u w))))
      (fun m => Z.IsWhittakerSpectralMeasure Sg (Z.R (α m) (Z.R (α m') w))) (fun x => F x * gA Sg r e A x)
      (fun x => F x * gA Sg r e A x * e x) _ _ (fun ε hε => ct0 μ₀ c₀ s0 _ hG0 ε hε)
      (fun ε hε => ct1 μ₁ c₁ s1 _ hG1 ε hε) ?_
    filter_upwards [ev0, ev1] with m e0 e1
    obtain ⟨ν₂, c₂, s2⟩ := hex _ _ e0
    obtain ⟨ν₃, c₃, s3⟩ := hex _ _ e1
    exact ⟨ν₂, c₂, ν₃, c₃, s2, s3, hM2 m m' B₀'' B₁'' e0 e1 ν₂ c₂ ν₃ c₃ s2 s3⟩
  obtain ⟨⟨BΩ, evΩ⟩, -, ctΩ⟩ := hG _ _ hgΩ
  obtain ⟨⟨Bw, evw⟩, -, ctw⟩ := hG _ _ hgw
  refine sandwich (fun i => Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) (cap p cj u w))) (fun i => Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) w))
    (fun x => F x * gA Sg r e A x) (fun x => F x * gA Sg r e A x * e x) _ _ (ctΩ ν' d' hSMΩ _ hG0)
    (ctw ν d hSMw _ hG1) ?_
  filter_upwards [evΩ, evw] with m' e0 e1
  obtain ⟨ν₂, c₂, s2⟩ := hex _ _ e0
  obtain ⟨ν₃, c₃, s3⟩ := hex _ _ e1
  exact ⟨ν₂, c₂, ν₃, c₃, s2, s3, hM1 m' BΩ Bw e0 e1 ν₂ c₂ ν₃ c₃ s2 s3⟩

end ArtinGaloisProofs.CapelliSmoothing
