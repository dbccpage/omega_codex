import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceLocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

def SliceFactorisationAtPlace {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' → ∀ u : ValuationSlice k, (∀ w ∈ u.support, w ∈ P) → u v = 0 →
    ∃ (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ) (hD hD' : ℤ → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (j₀ : ℤ)
      (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))),
      (∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, ∀ y g', h₀ (g' * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g') ∧ μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧
      (∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D.Φ) M (u + Finsupp.single v j) =
        fun a => h₀ a * hD j (prT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a)) ∧
      (∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D'.Φ) M (u + Finsupp.single v j) =
        fun a => h₀ a * hD' j (prT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a)) ∧
      (∀ j < j₀, hD j = 0 ∧ hD' j = 0) ∧
      (∀ j, IsLocallyConstant (hD j) ∧ HasCompactSupport (hD j) ∧ IsLocallyConstant (hD' j) ∧ HasCompactSupport (hD' j)) ∧
      (∀ h : (places k).split v, ∃ (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (c₀ : ℂ),
        c₀ ≠ 0 ∧ Continuous e ∧ Continuous e.symm ∧ (∀ y, ‖e y‖ = ‖y‖) ∧
        (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
        (∃ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K), V ∈ 𝓝 1 ∧ IsCompact V ∧
          (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
          ∀ j y (κ₁ κ₂ : (g.Qs v h).x.G (r' + 1)), κ₁.val ∈ V → κ₂.val ∈ V →
            (∀ i, κ₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
            (∀ i, κ₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
            ‖κ₁.val.det‖ = 1 → ‖κ₂.val.det‖ = 1 →
            hD j (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) = hD j y ∧ hD' j (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) = hD' j y) ∧
        ∀ W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant W → ∀ j,
          ∫ y, hD j y * W y ∂μ = c₀ * ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK (g.Qs v h) (2 * n + 1) (r' + 1) (D.Φs v h) (-j)
            (fun a₁ a₂ => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂)) M ∧
          ∫ y, hD' j y * W y ∂μ = c₀ * ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK (g.Qs v h) (2 * n + 1) (r' + 1) (D'.Φs v h) (-j)
            (fun a₁ a₂ => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂)) M) ∧
      (∀ h : ¬ (places k).split v, ∃ c₀ : ℂ, c₀ ≠ 0 ∧
        (∃ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K), V ∈ 𝓝 1 ∧ IsCompact V ∧
          (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
          ∀ j y (κ : (g.Qi v h).x.G (r' + 1)), κ.val ∈ V →
            (∀ i, κ.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) → ‖κ.val.det‖ = 1 →
            hD j (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h κ) = hD j y ∧ hD' j (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h κ) = hD' j y) ∧
        ∀ W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant W → ∀ j,
          ∫ y, hD j y * W y ∂μ = c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D.Φi v h) (-j)
            (fun a => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a)) M ∧
          ∫ y, hD' j y * W y ∂μ = c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D'.Φi v h) (-j)
            (fun a => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a)) M)

end glob

end ArtinGaloisProofs.SliceClassKernel
