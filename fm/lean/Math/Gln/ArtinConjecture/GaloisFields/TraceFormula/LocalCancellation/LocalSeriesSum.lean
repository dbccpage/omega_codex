import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.SliceReading
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.SliceKernel
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernelConditional
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TestDataBounded
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalDataOfSums
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section locl
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem sliceK_prod {G : Glob F k} (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ)
    (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK Q n r Φ t (fun a₁ a₂ => W₁ a₁ * W₂ a₂) s = Q.slice n r Φ t W₁ W₂ s := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK QS.slice
  simp only [mul_assoc]

theorem mirabolicInvariantSplit_mono {G : Glob F k} (Q : QS G) (m r' : ℕ) {V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)}
    (hV : V₀ ⊆ V) {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (h : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantSplit Q m r' V Φ) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantSplit Q m r' V₀ Φ := fun a₁ a₂ p₁ p₂ h₁ h₂ => h a₁ a₂ p₁ p₂ (hV h₁) (hV h₂)

theorem levS_monotone {G : Glob F k} (Q : QS G) (m r' : ℕ) {V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)}
    (hV : V₀ ⊆ V) {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} {E : SplitWhittakerFamily Q m Φ}
    (h : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.SplitLevelCompatible Q m r' V Φ E) : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.SplitLevelCompatible Q m r' V₀ Φ E :=
  fun o g₁ g₂ p₁ p₂ h₁ h₂ => h o g₁ g₂ p₁ p₂ (hV h₁) (hV h₂)

theorem mirabolicInvariantInert_mono {G : Glob F k} (Q : QL G) (m r' : ℕ) {V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)}
    (hV : V₀ ⊆ V) {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (h : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantInert Q m r' V Φ) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantInert Q m r' V₀ Φ := fun a p hp => h a p (hV hp)

theorem levi_mono {G : Glob F k} (Q : QL G) (m r' : ℕ) {V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)}
    (hV : V₀ ⊆ V) {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} {E : ArtinGalois.EllipticWhittakerLocal.Fam Q m Φ}
    (h : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.InertLevelCompatible Q m r' V Φ E) : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.InertLevelCompatible Q m r' V₀ Φ E := by
  intro o g₀ p ⟨p', hp', hl, he⟩
  exact h o g₀ p ⟨p', hV hp', hl, he⟩
end locl

section embl
variable {k : Fld} [NumberField k] [IsCMField k]

theorem w_ne_c (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) :
    (⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) ≠ ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩ := by
  intro hh
  have h1 : (g.Qs v h).w = conjOf (g.Qs v h).w := congrArg Subtype.val hh
  have h2 : conjOf v.1 ≠ v.1 := h
  rw [(g.hs v h).1] at h1
  exact h2 h1.symm

theorem embS_apply_chosenPlace (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (a₁ a₂ : (g.Qs v h).x.G r) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂ ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ = a₁ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint
  rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (w_ne_c g v h), mul_one]

theorem map_embS_apply_conjPlace (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (a₁ a₂ : (g.Qs v h).x.G r) :
    Matrix.GeneralLinearGroup.map e.toRingHom
      (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂ ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩) = a₂ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint
  rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (w_ne_c g v h).symm, one_mul]
  ext i j
  simp
end embl

section pks
variable {k : Fld} [NumberField k] [IsCMField k]

theorem pkg_split2 (g : GlobalChoices k) (n r' : ℕ) (M : ℝ) (v : (places k).V) (h : (places k).split v) (D D' : FiniteLocalData g n)
    (St : RamanujanSelberg.RealIsobaricSum k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (hD hD' : ℤ → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)))
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (c₀ : ℂ)
    (hlk : ∀ W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant W → ∀ j,
      ∫ y, hD j y * W y ∂μ = c₀ * ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK (g.Qs v h) (2 * n + 1) (r' + 1) (D.Φs v h) (-j)
        (fun a₁ a₂ => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂)) M ∧
      ∫ y, hD' j y * W y ∂μ = c₀ * ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK (g.Qs v h) (2 * n + 1) (r' + 1) (D'.Φs v h) (-j)
        (fun a₁ a₂ => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂)) M)
    (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1)) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1))
    (ω₁ ω₂ : (g.Qs v h).x.Kˣ →* ℂˣ)
    (hP1 : IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁))
    (hP2 : IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb)) (hTr : IsConjugateTransport₂ σb σ₂)
    (hg1 : σ₁.Generic) (hg2 : σ₂.Generic) (hx1 : HasExponentsBelowHalf σ₁) (hx2 : HasExponentsBelowHalf σ₂) (hc1 : σ₁.IsCentralCharacter ω₁) (hc2 : σ₂.IsCentralCharacter ω₂)
    (V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K)) (hV₀V : V₀ ⊆ V) (hV₀ : V₀ ∈ 𝓝 1)
    (hV₀c : IsCompact V₀) (hV₀m : ∀ p ∈ V₀, ∀ q ∈ V₀, p * q ∈ V₀)
    (ω ω' : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)) (E' : SplitWhittakerFamily (g.Qs v h) (2 * n) (D'.Φs v h))
    (hH : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D.Φs v h)) (hH' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D'.Φs v h))
    (hT : (g.Qs v h).Test ω (D.Φs v h)) (hU : IsUniformSplitFamily E) (hlev : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.SplitLevelCompatible (g.Qs v h) (2 * n) r' V (D.Φs v h) E)
    (hu : IsUnitaryCharacter₂ ω) (hT' : (g.Qs v h).Test ω' (D'.Φs v h)) (hU' : IsUniformSplitFamily E')
    (hlev' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.SplitLevelCompatible (g.Qs v h) (2 * n) r' V (D'.Φs v h) E') (hu' : IsUnitaryCharacter₂ ω')
    (C : ℂ) (W₁ W₂ : (g.Qs v h).x.G (r' + 1) → ℂ) (hW1 : W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹)
    (hW2 : W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ) (hs1 : SpecialD (g.Qs v h).D V₀ W₁) (hs2 : SpecialD (g.Qs v h).D V₀ W₂)
    (hlc1 : IsLocallyConstant W₁) (hlc2 : IsLocallyConstant W₂) (lj lj' : ℤ → ℂ)
    (hlj : ∀ j, lj j = C * ∫ y, hD j y * (W₁ (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩) *
      W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩))) ∂μ)
    (hlj' : ∀ j, lj' j = C * ∫ y, hD' j y * (W₁ (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩) *
      W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩))) ∂μ)
    (hs : Summable fun j => ‖lj j‖) (hs' : Summable fun j => ‖lj' j‖) :
    ∃ κ₀ L L' : ℂ, HasSum lj (κ₀ * L) ∧ HasSum lj' (κ₀ * L') ∧ SplitLocalIdentityData g n r' M v h D D' St L L' := by
  set iw : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ with hiw
  set ib : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩ with hib
  let Wg : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ := fun y => W₁ (y iw) * W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y ib))
  have hmap : Continuous (Matrix.GeneralLinearGroup.map (n := Fin (r' + 1)) e.toRingHom) :=
    Continuous.units_map _ (Continuous.matrix_map continuous_id he)
  have hWg : IsLocallyConstant Wg :=
    (hlc1.comp_continuous (continuous_apply iw)).mul (hlc2.comp_continuous (hmap.comp (continuous_apply ib)))
  have hemb : ∀ a₁ a₂, Wg (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂) = W₁ a₁ * W₂ a₂ := by
    intro a₁ a₂
    simp only [Wg]
    rw [embS_apply_chosenPlace, map_embS_apply_conjPlace]
  have hl : ∀ j, lj j = C * c₀ * (g.Qs v h).slice (2 * n + 1) (r' + 1) (D.Φs v h) (-j) W₁ W₂ M := by
    intro j
    rw [hlj j, (hlk Wg hWg j).1]
    simp only [hemb, sliceK_prod]
    ring
  have hl' : ∀ j, lj' j = C * c₀ * (g.Qs v h).slice (2 * n + 1) (r' + 1) (D'.Φs v h) (-j) W₁ W₂ M := by
    intro j
    rw [hlj' j, (hlk Wg hWg j).2]
    simp only [hemb, sliceK_prod]
    ring
  by_cases hC : C * c₀ = 0
  · refine ⟨0, 0, 0, ?_, ?_, ?_⟩
    · have : lj = fun _ => 0 := funext fun j => by rw [hl j, hC, zero_mul]
      rw [this, mul_zero]; exact hasSum_zero
    · have : lj' = fun _ => 0 := funext fun j => by rw [hl' j, hC, zero_mul]
      rw [this, mul_zero]; exact hasSum_zero
    · exact ⟨a, ε, rr, σ₁, σ₂, σb, ω₁, ω₂, V₀, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, ω, ω', E, E', hL, hP1, hP2, hTr, hg1, hg2, hx1, hx2, hc1, hc2, hV₀, hV₀c,
        hV₀m, mirabolicInvariantSplit_mono _ _ _ hV₀V hH, mirabolicInvariantSplit_mono _ _ _ hV₀V hH', hT, hU, levS_monotone _ _ _ hV₀V hlev, hu, hT', hU',
        levS_monotone _ _ _ hV₀V hlev', hu', fun i => i.elim0, by simp, by simp⟩
  · have sum1 : ∀ (lk : ℤ → ℂ) (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ),
        (∀ j, lk j = C * c₀ * (g.Qs v h).slice (2 * n + 1) (r' + 1) Φ (-j) W₁ W₂ M) → Summable (fun j => ‖lk j‖) →
        ∃ Li : ℂ, HasSum (fun t : ℤ => (g.Qs v h).slice (2 * n + 1) (r' + 1) Φ t W₁ W₂ M) Li ∧
          HasSum lk (C * c₀ * Li) := by
      intro lk Φ hlk' hsk
      have h1 : Summable fun j : ℤ => (g.Qs v h).slice (2 * n + 1) (r' + 1) Φ (-j) W₁ W₂ M := by
        refine Summable.of_norm ?_
        have : (fun j : ℤ => ‖(g.Qs v h).slice (2 * n + 1) (r' + 1) Φ (-j) W₁ W₂ M‖) =
            fun j => ‖C * c₀‖⁻¹ * ‖lk j‖ := by
          funext j
          rw [hlk' j, norm_mul (C * c₀), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hC), one_mul]
        rw [this]; exact hsk.mul_left _
      have h2 : Summable fun t : ℤ => (g.Qs v h).slice (2 * n + 1) (r' + 1) Φ t W₁ W₂ M :=
        (Equiv.neg ℤ).summable_iff.mp h1
      refine ⟨_, h2.hasSum, ?_⟩
      have h3 := ((Equiv.neg ℤ).hasSum_iff.mpr h2.hasSum).mul_left (C * c₀)
      exact h3.congr_fun fun j => hlk' j
    obtain ⟨Li, hLi, hsum⟩ := sum1 lj (D.Φs v h) hl hs
    obtain ⟨Li', hLi', hsum'⟩ := sum1 lj' (D'.Φs v h) hl' hs'
    refine ⟨C * c₀, Li, Li', hsum, hsum', ?_⟩
    exact ⟨a, ε, rr, σ₁, σ₂, σb, ω₁, ω₂, V₀, 1, fun _ => 1, fun _ => W₁, fun _ => W₂, fun _ => Li, fun _ => Li',
      ω, ω', E, E', hL, hP1, hP2, hTr, hg1, hg2, hx1, hx2, hc1, hc2, hV₀, hV₀c,
      hV₀m, mirabolicInvariantSplit_mono _ _ _ hV₀V hH, mirabolicInvariantSplit_mono _ _ _ hV₀V hH', hT, hU, levS_monotone _ _ _ hV₀V hlev, hu, hT', hU',
      levS_monotone _ _ _ hV₀V hlev', hu', fun _ => ⟨hW1, hW2, hs1, hs2, hLi, hLi'⟩, by simp, by simp⟩
end pks

section pki
variable {k : Fld} [NumberField k] [IsCMField k]

theorem embI_apply_place (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r : ℕ} (a : (g.Qi v h).x.G r) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩ = a := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint
  rw [Pi.mulSingle_eq_same]

theorem pkg_inert2 (g : GlobalChoices k) (n r' : ℕ) (M : ℝ) (v : (places k).V) (h : ¬ (places k).split v) (D D' : FiniteLocalData g n)
    (St : RamanujanSelberg.RealIsobaricSum k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (hD hD' : ℤ → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) (c₀ : ℂ)
    (hlk : ∀ W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant W → ∀ j,
      ∫ y, hD j y * W y ∂μ = c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D.Φi v h) (-j)
        (fun a => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a)) M ∧
      ∫ y, hD' j y * W y ∂μ = c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D'.Φi v h) (-j)
        (fun a => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a)) M)
    (lam : ℂ) (σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1)) (ωP : (g.Qi v h).x.Kˣ →* ℂˣ)
    (hlam : (g.Qi v h).Lam ε lam) (hlam0 : lam ≠ 0) (hP : IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ'))
    (hg : σ'.Generic) (hx : HasExponentsBelowHalf σ') (hc : σ'.IsCentralCharacter ωP)
    (V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (hV₀V : V₀ ⊆ V) (hV₀ : V₀ ∈ 𝓝 1)
    (hV₀c : IsCompact V₀) (hV₀m : ∀ p ∈ V₀, ∀ q ∈ V₀, p * q ∈ V₀)
    (ω ω' : (g.Qi v h).x.Kˣ →* ℂˣ) (E : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h))
    (E' : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D'.Φi v h))
    (hH : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D.Φi v h)) (hH' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D'.Φi v h))
    (hT : (g.Qi v h).Test ω (D.Φi v h)) (hU : IsUniformInertFamily E) (hlev : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.InertLevelCompatible (g.Qi v h) (2 * n) r' V (D.Φi v h) E)
    (hu : IsUnitaryCharacter₂ ω) (hT' : (g.Qi v h).Test ω' (D'.Φi v h)) (hU' : IsUniformInertFamily E')
    (hlev' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.InertLevelCompatible (g.Qi v h) (2 * n) r' V (D'.Φi v h) E') (hu' : IsUnitaryCharacter₂ ω')
    (C : ℂ) (W' : (g.Qi v h).x.G (r' + 1) → ℂ) (hW : W' ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹)
    (hs1 : SpecialD (g.Qi v h).Dx V₀ W') (hlc : IsLocallyConstant W') (lj lj' : ℤ → ℂ)
    (hlj : ∀ j, lj j = C * ∫ y, hD j y * W' (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩) ∂μ)
    (hlj' : ∀ j, lj' j = C * ∫ y, hD' j y * W' (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩) ∂μ)
    (hs : Summable fun j => ‖lj j‖) (hs' : Summable fun j => ‖lj' j‖) :
    ∃ κ₀ L L' : ℂ, HasSum lj (κ₀ * L) ∧ HasSum lj' (κ₀ * L') ∧ InertLocalIdentityData g n r' M v h D D' St L L' := by
  set iw : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩ with hiw
  let Wg : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ := fun y => W' (y iw)
  have hWg : IsLocallyConstant Wg := hlc.comp_continuous (continuous_apply iw)
  have hemb : ∀ a, Wg (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a) = W' a := fun a => by simp only [Wg]; rw [embI_apply_place]
  have hl : ∀ j, lj j = C * c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D.Φi v h) (-j) W' M := by
    intro j
    rw [hlj j, (hlk Wg hWg j).1]
    simp only [hemb]
    ring
  have hl' : ∀ j, lj' j = C * c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D'.Φi v h) (-j) W' M := by
    intro j
    rw [hlj' j, (hlk Wg hWg j).2]
    simp only [hemb]
    ring
  by_cases hC : C * c₀ = 0
  · refine ⟨0, 0, 0, ?_, ?_, ?_⟩
    · have : lj = fun _ => 0 := funext fun j => by rw [hl j, hC, zero_mul]
      rw [this, mul_zero]; exact hasSum_zero
    · have : lj' = fun _ => 0 := funext fun j => by rw [hl' j, hC, zero_mul]
      rw [this, mul_zero]; exact hasSum_zero
    · exact ⟨a, ε, rr, lam, σ', ωP, V₀, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        ω, ω', E, E', hL, hlam, hlam0, hP, hg, hx, hc, hV₀, hV₀c, hV₀m, mirabolicInvariantInert_mono _ _ _ hV₀V hH,
        mirabolicInvariantInert_mono _ _ _ hV₀V hH', hT, hU, levi_mono _ _ _ hV₀V hlev, hu, hT', hU', levi_mono _ _ _ hV₀V hlev', hu',
        fun i => i.elim0, by simp, by simp⟩
  · have sum1 : ∀ (lk : ℤ → ℂ) (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
        (∀ j, lk j = C * c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) Φ (-j) W' M) → Summable (fun j => ‖lk j‖) →
        ∃ Li : ℂ, HasSum (fun t : ℤ => (g.Qi v h).slice (2 * n + 1) (r' + 1) Φ t W' M) Li ∧
          HasSum lk (C * c₀ * Li) := by
      intro lk Φ hlk' hsk
      have h1 : Summable fun j : ℤ => (g.Qi v h).slice (2 * n + 1) (r' + 1) Φ (-j) W' M := by
        refine Summable.of_norm ?_
        have : (fun j : ℤ => ‖(g.Qi v h).slice (2 * n + 1) (r' + 1) Φ (-j) W' M‖) =
            fun j => ‖C * c₀‖⁻¹ * ‖lk j‖ := by
          funext j
          rw [hlk' j, norm_mul (C * c₀), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hC), one_mul]
        rw [this]; exact hsk.mul_left _
      have h2 : Summable fun t : ℤ => (g.Qi v h).slice (2 * n + 1) (r' + 1) Φ t W' M :=
        (Equiv.neg ℤ).summable_iff.mp h1
      refine ⟨_, h2.hasSum, ?_⟩
      have h3 := ((Equiv.neg ℤ).hasSum_iff.mpr h2.hasSum).mul_left (C * c₀)
      exact h3.congr_fun fun j => hlk' j
    obtain ⟨Li, hLi, hsum⟩ := sum1 lj (D.Φi v h) hl hs
    obtain ⟨Li', hLi', hsum'⟩ := sum1 lj' (D'.Φi v h) hl' hs'
    refine ⟨C * c₀, Li, Li', hsum, hsum', ?_⟩
    exact ⟨a, ε, rr, lam, σ', ωP, V₀, 1, fun _ => 1, fun _ => W', fun _ => Li, fun _ => Li',
      ω, ω', E, E', hL, hlam, hlam0, hP, hg, hx, hc, hV₀, hV₀c, hV₀m, mirabolicInvariantInert_mono _ _ _ hV₀V hH,
      mirabolicInvariantInert_mono _ _ _ hV₀V hH', hT, hU, levi_mono _ _ _ hV₀V hlev, hu, hT', hU', levi_mono _ _ _ hV₀V hlev', hu',
      fun _ => ⟨hW, hs1, hLi, hLi'⟩, by simp, by simp⟩
end pki

end ArtinGaloisProofs.SliceClassKernel
