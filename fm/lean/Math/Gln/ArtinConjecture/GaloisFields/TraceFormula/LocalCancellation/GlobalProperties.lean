import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.TotalVariationBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

structure GlobalRankProperties {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) : Type where
  jS : ℕ
  hSg : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
    (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
    Z.Sob jS B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ),
      Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν'
  jA : ℕ
  CA : ℝ
  uniformSliceProperty : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
    Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w →
    (∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d ∧ ν Set.univ ≤ ENNReal.ofReal (CA * L ^ CA * B)) ∧
    ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : ArtinGalois.Pair.Dat k → ℂ, Measurable F →
      (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν'
  CL : ℝ
  hLB : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k),
    m ≤ r → IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) → ‖lift Sg π F x‖ ≤ CL
  hLM : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Continuous F →
    Measurable (lift Sg π F)
  jT : ℕ
  hTV : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
    (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
    Z.Sob jT B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∫⁻ x, ‖d x‖ₑ ∂ν = ∫⁻ x, ‖d' x‖ₑ ∂ν'
  jM : ℕ
  spectralMeasure_kernel : ∀ (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ), ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses Z jM Sg T h₀ →
    ∃ (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (K : ArtinGalois.Pair.Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ), IsFiniteMeasure ν₀ ∧
      (∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → Measurable fun x => K x h) ∧
      (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x) ∧ ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z Sg T h₀ ν₀ K

section spu
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}

def SlicePeriodAtClass {r : ℕ} (c : Cf (base T) r) (v : (places k).V) (u : ValuationSlice k) (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k))
    (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ) (S₀ : Finset (RamanujanSelberg.Pl k))
    (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (ℓ : ℤ → ArtinGalois.Pair.Dat k → ℂ) : Prop :=
  ∀ G : (Fin c.1 → ℝ) → ℂ, Continuous G → HasCompactSupport G →
    (∀ j : ℤ, ∫ x, lift (Sg (u + Finsupp.single v j)) c.2.1 G x * d (u + Finsupp.single v j) x
        ∂ν (u + Finsupp.single v j) = ∫ x, lift S₀ c.2.1 G x * ℓ j x ∂ν₀) ∧
    (∀ j : ℤ, Integrable (fun x => lift S₀ c.2.1 G x * ℓ j x) ν₀) ∧
    Summable fun j : ℤ => ∫ x, ‖lift S₀ c.2.1 G x * ℓ j x‖ ∂ν₀

theorem slicePeriodAtClass_zero {r' : ℕ} (g : GlobalChoices k) (Gf : GlobalRankProperties (g.Z (r' + 1))) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (c : Cf (base T) (r' + 1)) (v : (places k).V) (u : ValuationSlice k) (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k))
    (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ)
    (hsl : ∀ t, (g.Z (r' + 1)).Unr (Sg t) ∧ (g.Z (r' + 1)).InPoincareClosure (Sg t) ((g.Z (r' + 1)).P (slice g N (r' + 1) Φ M t)) ∧
      (g.Z (r' + 1)).IsWhittakerSpectralMeasure (Sg t) ((g.Z (r' + 1)).P (slice g N (r' + 1) Φ M t)) (ν t) (d t))
    (hz : ∀ j : ℤ, slice g N (r' + 1) Φ M (u + Finsupp.single v j) = fun _ => 0) (S₀ : Finset (RamanujanSelberg.Pl k)) :
    SlicePeriodAtClass c v u Sg ν d S₀ 0 (fun _ _ => 0) := by
  intro G hG hGc
  refine ⟨fun j => ?_, fun j => by simp, by simp⟩
  rw [integral_zero_measure]
  obtain ⟨hU, hI, hSM⟩ := hsl (u + Finsupp.single v j)
  rw [hz j, P_zero] at hI hSM
  obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
  have hm : c.1.val ≤ r' + 1 := Nat.lt_succ_iff.mp c.1.isLt
  obtain ⟨Fc, hFc, hFcx⟩ := lift_cut (r := r' + 1) (Sg (u + Finsupp.single v j)) c.2.1 G
    (Gf.hLM _ c.1 c.2.1 G hG) Gf.CL (max BG 0) (fun t => (hBG t).trans (le_max_left _ _)) (le_max_right _ _)
    (fun S x hX F hF => Gf.hLB _ c.1 c.2.1 S x hm hX F hF)
  have a1 : ∫ x, lift (Sg (u + Finsupp.single v j)) c.2.1 G x * d (u + Finsupp.single v j) x ∂ν (u + Finsupp.single v j) =
      ∫ x, Fc x * d (u + Finsupp.single v j) x ∂ν (u + Finsupp.single v j) :=
    integral_congr_ae (hSM.2.2.2.1.mono fun x hx => by dsimp only; rw [hFcx x hx])
  rw [a1]
  exact integral_spectralData_zero _ Gf.jA Gf.CA Gf.uniformSliceProperty _ hU hI _ _ hSM Fc hFc
end spu

section spunz
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}

theorem fiber_summable {P : Finset (places k).V} {v : (places k).V} (hv : v ∈ P) {u : ValuationSlice k}
    (hu : ∀ w ∈ u.support, w ∈ P) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k))
    (hsum : ∑' t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P}, ν t.1 Set.univ < ⊤) :
    Summable fun j : ℤ => (ν (u + Finsupp.single v j) Set.univ).toReal := by
  let f : ℤ → {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P} := fun j => ⟨u + Finsupp.single v j, fun w hw => by
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact hu w h
    · rw [Finsupp.support_single_subset h |> Finset.mem_singleton.mp]; exact hv⟩
  have hf : Function.Injective f := by
    intro j j' hjj
    have := congrArg (fun t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P} => t.1 v) hjj
    simpa [f] using this
  have h1 : ∑' j, ν (f j).1 Set.univ ≤ ∑' t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P}, ν t.1 Set.univ :=
    ENNReal.tsum_comp_le_tsum_of_injective hf (fun t => ν t.1 Set.univ)
  exact ENNReal.summable_toReal (lt_of_le_of_lt h1 hsum).ne

theorem slicePeriodAtClass_of_factorisation {r' : ℕ} (g : GlobalChoices k) (Gf : GlobalRankProperties (g.Z (r' + 1))) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (c : Cf (base T) (r' + 1)) {P : Finset (places k).V} {v : (places k).V} (hv : v ∈ P) {u : ValuationSlice k}
    (hu : ∀ w ∈ u.support, w ∈ P) (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k))
    (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ)
    (hsl : ∀ t, (g.Z (r' + 1)).Unr (Sg t) ∧ (g.Z (r' + 1)).InPoincareClosure (Sg t) ((g.Z (r' + 1)).P (slice g N (r' + 1) Φ M t)) ∧
      (g.Z (r' + 1)).IsWhittakerSpectralMeasure (Sg t) ((g.Z (r' + 1)).P (slice g N (r' + 1) Φ M t)) (ν t) (d t))
    (hsum : ∑' t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P}, ν t.1 Set.univ < ⊤)
    {T₀ : Finset (RamanujanSelberg.Pl k)} (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ) (hD : ℤ → GT T₀ (r' + 1) → ℂ)
    (hprod : ∀ j, slice g N (r' + 1) Φ M (u + Finsupp.single v j) = fun a => h₀ a * hD j (prT T₀ a))
    (hlc : ∀ j, IsLocallyConstant (hD j)) (hcs : ∀ j, HasCompactSupport (hD j))
    {S₀ : Finset (RamanujanSelberg.Pl k)} (hreg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.IsRegularSliceOffPlace (g.Z (r' + 1)) S₀ T₀ h₀) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {Kx : ArtinGalois.Pair.Dat k → (GT T₀ (r' + 1) → ℂ) →ₗ[ℂ] ℂ} (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x)
    (hKm : ∀ f : GT T₀ (r' + 1) → ℂ, IsLocallyConstant f → HasCompactSupport f → Measurable fun x => Kx x f)
    (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ T₀ h₀ ν₀ Kx) :
    SlicePeriodAtClass c v u Sg ν d S₀ ν₀ (fun j x => Kx x (hD j)) ∧
      ∀ᵐ x ∂ν₀, Summable fun j => ‖Kx x (hD j)‖ := by
  have hdata : ∀ j, (g.Z (r' + 1)).Unr (Sg (u + Finsupp.single v j)) ∧
      (g.Z (r' + 1)).InPoincareClosure (Sg (u + Finsupp.single v j)) ((g.Z (r' + 1)).P fun a => h₀ a * hD j (prT T₀ a)) ∧
      (g.Z (r' + 1)).IsWhittakerSpectralMeasure (Sg (u + Finsupp.single v j)) ((g.Z (r' + 1)).P fun a => h₀ a * hD j (prT T₀ a))
        (ν (u + Finsupp.single v j)) (d (u + Finsupp.single v j)) := by
    intro j
    have := hsl (u + Finsupp.single v j)
    rw [hprod j] at this
    exact this
  have hfs := fiber_summable hv hu ν hsum
  have hm : c.1.val ≤ r' + 1 := Nat.lt_succ_iff.mp c.1.isLt
  refine ⟨fun G hG hGc => slice_per (g.Z (r' + 1)) hreg hX0 hK hKm Gf.jS Gf.hSg Gf.jA
    (fun Sg w L B hU hI hL hLev hB hSob => (Gf.uniformSliceProperty Sg w L B hU hI hL hLev hB hSob).1.imp fun ν hν => hν.imp fun d hd => hd.1)
    Gf.CL Gf.hLB Gf.hLM Gf.jT Gf.hTV hD hlc hcs (fun j => Sg (u + Finsupp.single v j))
    (fun j => ν (u + Finsupp.single v j)) (fun j => d (u + Finsupp.single v j)) hdata hfs c.2.1 hm G hG hGc, ?_⟩
  have hb : ∀ j, Integrable (fun x => Kx x (hD j)) ν₀ ∧ ∫ x, ‖Kx x (hD j)‖ ∂ν₀ ≤ (ν (u + Finsupp.single v j) Set.univ).toReal :=
    fun j => tvK (g.Z (r' + 1)) hreg hK hKm Gf.jA
      (fun Sg w L B hU hI hL hLev hB hSob => (Gf.uniformSliceProperty Sg w L B hU hI hL hLev hB hSob).1.imp fun ν hν => hν.imp fun d hd => hd.1)
      Gf.jT Gf.hTV (hD j) (hlc j) (hcs j) _ _ _ (hdata j).1 (hdata j).2.1 (hdata j).2.2
  exact ae_summable_of (fun j x => Kx x (hD j)) (fun j => (hb j).1)
    (Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => (hb j).2) hfs)
end spunz

section apk
theorem choose_ae {X : Type} [MeasurableSpace X] {ν : Measure X} {A : X → ℂ → ℂ → ℂ → Prop}
    (h : ∀ᵐ x ∂ν, ∃ a b c, A x a b c) : ∃ fa fb fc : X → ℂ, ∀ᵐ x ∂ν, A x (fa x) (fb x) (fc x) := by
  classical
  refine ⟨fun x => if hx : ∃ a b c, A x a b c then hx.choose else 0,
    fun x => if hx : ∃ a b c, A x a b c then hx.choose_spec.choose else 0,
    fun x => if hx : ∃ a b c, A x a b c then hx.choose_spec.choose_spec.choose else 0, ?_⟩
  filter_upwards [h] with x hx
  simp only [dif_pos hx]
  exact hx.choose_spec.choose_spec.choose_spec

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ae_localSeries_split (g : GlobalChoices k) (n r' : ℕ) (M : ℝ) (v : (places k).V) (h : (places k).split v) (D D' : FiniteLocalData g n)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {S₀ : Finset (RamanujanSelberg.Pl k)} {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {Kx : ArtinGalois.Pair.Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hD hD' : ℤ → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)))
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (c₀ : ℂ)
    (hlk : ∀ W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant W → ∀ j,
      ∫ y, hD j y * W y ∂μ = c₀ * ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK (g.Qs v h) (2 * n + 1) (r' + 1) (D.Φs v h) (-j)
        (fun a₁ a₂ => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂)) M ∧
      ∫ y, hD' j y * W y ∂μ = c₀ * ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK (g.Qs v h) (2 * n + 1) (r' + 1) (D'.Φs v h) (-j)
        (fun a₁ a₂ => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a₁ a₂)) M)
    (hDX' : ∀ (St : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum S₀ (r' + 1) St x →
      ∃ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1)) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1))
        (ω₁ ω₂ : (g.Qs v h).x.Kˣ →* ℂˣ),
        IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁) ∧
        IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
        σ₁.Generic ∧ σb.Generic ∧ σ₂.Generic ∧ HasExponentsBelowHalf σ₁ ∧ HasExponentsBelowHalf σ₂ ∧ σ₁.IsCentralCharacter ω₁ ∧ σ₂.IsCentralCharacter ω₂)
    (V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K)) (hV₀V : V₀ ⊆ V) (hV₀ : V₀ ∈ 𝓝 1)
    (hV₀c : IsCompact V₀) (hV₀m : ∀ p ∈ V₀, ∀ q ∈ V₀, p * q ∈ V₀)
    (ω ω' : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)) (E' : SplitWhittakerFamily (g.Qs v h) (2 * n) (D'.Φs v h))
    (hH : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D.Φs v h)) (hH' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D'.Φs v h))
    (hT : (g.Qs v h).Test ω (D.Φs v h)) (hU : IsUniformSplitFamily E) (hlev : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.SplitLevelCompatible (g.Qs v h) (2 * n) r' V (D.Φs v h) E)
    (hu : IsUnitaryCharacter₂ ω) (hT' : (g.Qs v h).Test ω' (D'.Φs v h)) (hU' : IsUniformSplitFamily E')
    (hlev' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.SplitLevelCompatible (g.Qs v h) (2 * n) r' V (D'.Φs v h) E') (hu' : IsUnitaryCharacter₂ ω')
    (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x)
    (hs1 : ∀ᵐ x ∂ν₀, Summable fun j => ‖Kx x (hD j)‖) (hs2 : ∀ᵐ x ∂ν₀, Summable fun j => ‖Kx x (hD' j)‖)
    (hKS : ∀ᵐ x ∂ν₀, ∀ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x →
      ∀ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1)) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1)),
      IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb) →
      IsConjugateTransport₂ σb σ₂ → σ₁.Generic → σb.Generic → σ₂.Generic →
      ∃ (C : ℂ) (W₁ W₂ : (g.Qs v h).x.G (r' + 1) → ℂ), W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹ ∧ W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ ∧
        SpecialD (g.Qs v h).D V₀ W₁ ∧ SpecialD (g.Qs v h).D V₀ W₂ ∧ IsLocallyConstant W₁ ∧ IsLocallyConstant W₂ ∧
        ∀ i, Kx x (Sum.elim hD hD' i) = C * ∫ y, Sum.elim hD hD' i y * (W₁ (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩) *
          W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩))) ∂μ) :
    ∀ᵐ x ∂ν₀, ∃ κ₀ L L' : ℂ, HasSum (fun j => Kx x (hD j)) (κ₀ * L) ∧ HasSum (fun j => Kx x (hD' j)) (κ₀ * L') ∧
      ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
        (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St L L') ∧
        (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St L L') := by
  filter_upwards [hX0, hs1, hs2, hKS] with x hX hx1 hx2 hks
  obtain ⟨St, hSt⟩ := hX
  obtain ⟨σ₁, σ₂, σb, ω₁, ω₂, hP1, hP2, hTr, hg1, hgb, hg2, hxb1, hxb2, hc1, hc2⟩ := hDX' St x hSt
  obtain ⟨C, W₁, W₂, hW1, hW2, hsp1, hsp2, hlc1, hlc2, hK⟩ := hks St hSt σ₁ σ₂ σb hP1 hP2 hTr hg1 hgb hg2
  obtain ⟨κ₀, L, L', h1, h2, hpk⟩ := pkg_split2 g n r' M v h D D' St a ε rr hL hD hD' μ e he c₀ hlk σ₁ σ₂ σb ω₁ ω₂
    hP1 hP2 hTr hg1 hg2 hxb1 hxb2 hc1 hc2 V V₀ hV₀V hV₀ hV₀c hV₀m ω ω' E E' hH hH' hT hU hlev hu hT' hU' hlev' hu'
    C W₁ W₂ hW1 hW2 hsp1 hsp2 hlc1 hlc2 (fun j => Kx x (hD j)) (fun j => Kx x (hD' j))
    (fun j => hK (Sum.inl j)) (fun j => hK (Sum.inr j)) hx1 hx2
  exact ⟨κ₀, L, L', h1, h2, St, hSt, fun _ => hpk, fun h' => absurd h h'⟩
end apk

section apki
variable {k : Fld} [NumberField k] [IsCMField k]

theorem ae_localSeries_inert (g : GlobalChoices k) (n r' : ℕ) (M : ℝ) (v : (places k).V) (h : ¬ (places k).split v) (D D' : FiniteLocalData g n)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {S₀ : Finset (RamanujanSelberg.Pl k)} {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {Kx : ArtinGalois.Pair.Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hD hD' : ℤ → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) (c₀ : ℂ)
    (hlk : ∀ W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant W → ∀ j,
      ∫ y, hD j y * W y ∂μ = c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D.Φi v h) (-j)
        (fun a => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a)) M ∧
      ∫ y, hD' j y * W y ∂μ = c₀ * (g.Qi v h).slice (2 * n + 1) (r' + 1) (D'.Φi v h) (-j)
        (fun a => W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a)) M)
    (hDX' : ∀ (St : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum S₀ (r' + 1) St x →
      ∃ (lam : ℂ) (σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1)) (ωP : (g.Qi v h).x.Kˣ →* ℂˣ),
        (g.Qi v h).Lam ε lam ∧ lam ≠ 0 ∧ IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ') ∧
        σ'.Generic ∧ HasExponentsBelowHalf σ' ∧ σ'.IsCentralCharacter ωP)
    (V V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (hV₀V : V₀ ⊆ V) (hV₀ : V₀ ∈ 𝓝 1)
    (hV₀c : IsCompact V₀) (hV₀m : ∀ p ∈ V₀, ∀ q ∈ V₀, p * q ∈ V₀)
    (ω ω' : (g.Qi v h).x.Kˣ →* ℂˣ) (E : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h))
    (E' : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D'.Φi v h))
    (hH : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D.Φi v h)) (hH' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D'.Φi v h))
    (hT : (g.Qi v h).Test ω (D.Φi v h)) (hU : IsUniformInertFamily E) (hlev : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.InertLevelCompatible (g.Qi v h) (2 * n) r' V (D.Φi v h) E)
    (hu : IsUnitaryCharacter₂ ω) (hT' : (g.Qi v h).Test ω' (D'.Φi v h)) (hU' : IsUniformInertFamily E')
    (hlev' : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.InertLevelCompatible (g.Qi v h) (2 * n) r' V (D'.Φi v h) E') (hu' : IsUnitaryCharacter₂ ω')
    (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x)
    (hs1 : ∀ᵐ x ∂ν₀, Summable fun j => ‖Kx x (hD j)‖) (hs2 : ∀ᵐ x ∂ν₀, Summable fun j => ‖Kx x (hD' j)‖)
    (hKS : ∀ᵐ x ∂ν₀, ∀ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x →
      ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1), IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ') → σ'.Generic →
      ∃ (C : ℂ) (W' : (g.Qi v h).x.G (r' + 1) → ℂ), W' ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ ∧ SpecialD (g.Qi v h).Dx V₀ W' ∧
        IsLocallyConstant W' ∧
        ∀ i, Kx x (Sum.elim hD hD' i) = C * ∫ y, Sum.elim hD hD' i y * W' (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩) ∂μ) :
    ∀ᵐ x ∂ν₀, ∃ κ₀ L L' : ℂ, HasSum (fun j => Kx x (hD j)) (κ₀ * L) ∧ HasSum (fun j => Kx x (hD' j)) (κ₀ * L') ∧
      ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
        (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St L L') ∧
        (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St L L') := by
  filter_upwards [hX0, hs1, hs2, hKS] with x hX hx1 hx2 hks
  obtain ⟨St, hSt⟩ := hX
  obtain ⟨lam, σ', ωP, hlam, hlam0, hP, hg, hxb, hc⟩ := hDX' St x hSt
  obtain ⟨C, W', hW, hsp, hlc, hK⟩ := hks St hSt σ' hP hg
  obtain ⟨κ₀, L, L', h1, h2, hpk⟩ := pkg_inert2 g n r' M v h D D' St a ε rr hL hD hD' μ c₀ hlk lam σ' ωP hlam hlam0
    hP hg hxb hc V V₀ hV₀V hV₀ hV₀c hV₀m ω ω' E E' hH hH' hT hU hlev hu hT' hU' hlev' hu' C W' hW hsp hlc
    (fun j => Kx x (hD j)) (fun j => Kx x (hD' j)) (fun j => hK (Sum.inl j)) (fun j => hK (Sum.inr j)) hx1 hx2
  exact ⟨κ₀, L, L', h1, h2, St, hSt, fun h' => absurd h' h, fun _ => hpk⟩
end apki

end ArtinGaloisProofs.SliceClassKernel
