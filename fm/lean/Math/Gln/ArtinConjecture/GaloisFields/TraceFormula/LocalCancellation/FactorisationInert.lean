import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.FactorisationSplit
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section inl
variable {k : Fld} [NumberField k] [IsCMField k]

def gtHomeoI (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r : ℕ) :
    GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r ≃ₜ (g.Qi v h).x.G r where
  toFun y := y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩
  invFun a := ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h a
  left_inv y := by
    funext t
    rcases placeAbove_eq_of_inert g v h t with rfl
    exact embI_apply_place g v h _
  right_inv a := embI_apply_place g v h a
  continuous_toFun := continuous_apply _
  continuous_invFun := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint
    exact continuous_mulSingle (A := fun t : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v => GL (Fin r) (t.1.adicCompletion k))
      (⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v)

def inertSlice {F k₀ : Type} [Field F] [NumberField F] [Field k₀] [NumberField k₀] [Algebra F k₀] {G : Glob F k₀} (Q : QL G)
    (N r : ℕ) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (t : ℤ) (a : Q.x.G r) : ℂ :=
  if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral N r Φ a else 0

theorem localOrbitalSliceInert_eq (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r N : ℕ}
    (Φl : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ) (M : ℝ) (j : ℤ) :
    (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) =
      fun y => inertSlice (g.Qi v h) N r Φl (-j) (gtHomeoI g v h r y) * (((RamanujanSelberg.q v.1 ^ (-j) : ℝ)) : ℂ) ^ (M : ℂ) := by
  funext y
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert inertSlice
  show _ = (if ‖(y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩).val.det‖ = (((g.Qi v h).x.q : ℕ) : ℝ) ^ (-j) then _ else _) * _
  rw [residueCard_inertPlace_eq g v h]
  split_ifs with hc
  · rw [hc]; rfl
  · rw [zero_mul]

theorem localOrbitalSliceInert_props (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r N : ℕ}
    (Φl : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ) (M : ℝ)
    (hF : ∀ t : ℤ, IsLocallyConstant (inertSlice (g.Qi v h) N r Φl t) ∧ HasCompactSupport (inertSlice (g.Qi v h) N r Φl t))
    (j : ℤ) :
    IsLocallyConstant (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) ∧
      HasCompactSupport (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) := by
  rw [localOrbitalSliceInert_eq g v h Φl M j]
  obtain ⟨h1, h2⟩ := hF (-j)
  refine ⟨(h1.comp_continuous (gtHomeoI g v h r).continuous).mul (IsLocallyConstant.const _), ?_⟩
  exact (h2.comp_homeomorph (gtHomeoI g v h r)).mul_right

theorem localOrbitalSliceInert_zero (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r N : ℕ}
    (Φl : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ) (M : ℝ) (t₀ : ℤ)
    (hz : ∀ t : ℤ, t₀ < t → ∀ a : (g.Qi v h).x.G r, ‖a.val.det‖ = ((g.Qi v h).x.q : ℝ) ^ t →
      (g.Qi v h).InertSliceIntegral N r Φl a = 0) (j : ℤ) (hj : j < -t₀) :
    (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) = 0 := by
  funext y
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert
  split_ifs with hc
  · rw [hz (-j) (by omega) _ (by rw [residueCard_inertPlace_eq g v h]; exact hc), zero_mul]; rfl
  · rfl

theorem localOrbitalSliceInert_inv (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r' N : ℕ}
    (Φl : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ) (M : ℝ)
    (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K))
    (hHH : ∀ a p : (g.Qi v h).x.G (r' + 1), p.val ∈ V →
      (∀ j, p.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      (g.Qi v h).InertSliceIntegral N (r' + 1) Φl (a * p) = (g.Qi v h).InertSliceIntegral N (r' + 1) Φl a)
    (j : ℤ) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)) (κ : (g.Qi v h).x.G (r' + 1)) (h1 : κ.val ∈ V)
    (m1 : ∀ i, κ.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) (d1 : ‖κ.val.det‖ = 1) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h Φl M j (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h κ) = ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h Φl M j y := by
  have hw : (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h κ) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩ = y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩ * κ := by
    rw [Pi.mul_apply, embI_apply_place]
  have nd : ‖((y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h κ) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩).val.det‖ =
      ‖(y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩).val.det‖ := by
    rw [hw, Units.val_mul, Matrix.det_mul, norm_mul, d1, mul_one]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert
  rw [nd, hw, hHH _ _ h1 m1]
end inl

section fp
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

set_option maxHeartbeats 800000 in
theorem sliceFactorisationAtPlace_of_localFactors (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) (hr : 2 * (r' + 1) < 2 * n + 1)
    (hHF : ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.HFactB T gc g n O κ Tw S M r') (hLS : ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocS2) (hLI : ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocI2)
    (hKS : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkS2) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkI2) : SliceFactorisationAtPlace T gc g n O κ Tw S M r' := by
  intro P v D D' hv hD hD' hA hb hb' u hu hu0
  obtain ⟨H₀, hH₀T, hsp, hin⟩ := hHF v D D' hD hD' hA
  by_cases h : (places k).split v
  · obtain ⟨e, he, hes, hiso, hek, hH⟩ := hsp h
    obtain ⟨ω, E, hT, -⟩ := hD.2.1 v h
    obtain ⟨ω', E', hT', -⟩ := hD'.2.1 v h
    obtain ⟨t₀, V₁, hV₁, hV₁c, hV₁m, hz₁, hinv₁, hsl₁⟩ := hLS _ _ g.G (g.Qs v h) (2 * n) r' ω (D.Φs v h) hT hr
    obtain ⟨t₀', V₂, hV₂, hV₂c, hV₂m, hz₂, hinv₂, hsl₂⟩ := hLS _ _ g.G (g.Qs v h) (2 * n) r' ω' (D'.Φs v h) hT' hr
    obtain ⟨μ, c₀, hμH, hμR, hc₀, hlk⟩ := hKS k g v h r' e he hes hiso hek
    refine ⟨h0f v u H₀ M, fun j => ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e (D.Φs v h) M j,
      fun j => ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e (D'.Φs v h) M j, -(max t₀ t₀'), μ, h0f_mul_jFin g v u H₀ M hH₀T, hμH, hμR,
      fun j => slice_prod_s g n r' _ M v h u hu0 H₀ e (D.Φs v h) (fun a => (hH a).1) j,
      fun j => slice_prod_s g n r' _ M v h u hu0 H₀ e (D'.Φs v h) (fun a => (hH a).2) j,
      fun j hj => ⟨splitLocalFactor_eq_zero_of_lt g v h e hiso _ M t₀ hz₁ j (by omega), splitLocalFactor_eq_zero_of_lt g v h e hiso _ M t₀' hz₂ j (by omega)⟩,
      fun j => ⟨(splitLocalFactor_hasCompactSupport g v h e he hes hiso _ M hsl₁ j).1, (splitLocalFactor_hasCompactSupport g v h e he hes hiso _ M hsl₁ j).2,
        (splitLocalFactor_hasCompactSupport g v h e he hes hiso _ M hsl₂ j).1, (splitLocalFactor_hasCompactSupport g v h e he hes hiso _ M hsl₂ j).2⟩,
      fun h' => ⟨e, c₀, hc₀, he, hes, hiso, hek, ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, hV₁c.inter hV₂c,
        fun p hp q hq => ⟨hV₁m p hp.1 q hq.1, hV₂m p hp.2 q hq.2⟩,
        fun j y κ₁ κ₂ h1 h2 m1 m2 d1 d2 =>
          ⟨splitLocalFactor_mirabolic_invariant g v h e hiso _ M (V₁ ∩ V₂) (fun a₁ a₂ p₁ p₂ q1 q2 => hinv₁ a₁ a₂ p₁ p₂ q1.1 q2.1) j y κ₁ κ₂
            h1 h2 m1 m2 d1 d2,
           splitLocalFactor_mirabolic_invariant g v h e hiso _ M (V₁ ∩ V₂) (fun a₁ a₂ p₁ p₂ q1 q2 => hinv₂ a₁ a₂ p₁ p₂ q1.2 q2.2) j y κ₁ κ₂
            h1 h2 m1 m2 d1 d2⟩⟩,
        fun W hW j => ⟨hlk (2 * n + 1) (D.Φs v h) M hsl₁ j W hW, hlk (2 * n + 1) (D'.Φs v h) M hsl₂ j W hW⟩⟩,
      fun h' => absurd h h'⟩
  · have hH := hin h
    obtain ⟨ω, E, hT, -⟩ := hD.2.2 v h
    obtain ⟨ω', E', hT', -⟩ := hD'.2.2 v h
    obtain ⟨t₀, V₁, hV₁, hV₁c, hV₁m, hz₁, hinv₁, hsl₁⟩ := hLI _ _ g.G (g.Qi v h) (2 * n) r' ω (D.Φi v h) hT hr
    obtain ⟨t₀', V₂, hV₂, hV₂c, hV₂m, hz₂, hinv₂, hsl₂⟩ := hLI _ _ g.G (g.Qi v h) (2 * n) r' ω' (D'.Φi v h) hT' hr
    obtain ⟨μ, c₀, hμH, hμR, hc₀, hlk⟩ := hKI k g v h r'
    refine ⟨h0f v u H₀ M, fun j => ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h (D.Φi v h) M j,
      fun j => ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h (D'.Φi v h) M j, -(max t₀ t₀'), μ, h0f_mul_jFin g v u H₀ M hH₀T, hμH, hμR,
      fun j => slice_prod_i g n r' _ M v h u hu0 H₀ (D.Φi v h) (fun a => (hH a).1) j,
      fun j => slice_prod_i g n r' _ M v h u hu0 H₀ (D'.Φi v h) (fun a => (hH a).2) j,
      fun j hj => ⟨localOrbitalSliceInert_zero g v h _ M t₀ hz₁ j (by omega), localOrbitalSliceInert_zero g v h _ M t₀' hz₂ j (by omega)⟩,
      fun j => ⟨(localOrbitalSliceInert_props g v h _ M hsl₁ j).1, (localOrbitalSliceInert_props g v h _ M hsl₁ j).2,
        (localOrbitalSliceInert_props g v h _ M hsl₂ j).1, (localOrbitalSliceInert_props g v h _ M hsl₂ j).2⟩,
      fun h' => absurd h' h,
      fun h' => ⟨c₀, hc₀, ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, hV₁c.inter hV₂c,
        fun p hp q hq => ⟨hV₁m p hp.1 q hq.1, hV₂m p hp.2 q hq.2⟩,
        fun j y κ₁ h1 m1 d1 =>
          ⟨localOrbitalSliceInert_inv g v h _ M (V₁ ∩ V₂) (fun a p q1 => hinv₁ a p q1.1) j y κ₁ h1 m1 d1,
           localOrbitalSliceInert_inv g v h _ M (V₁ ∩ V₂) (fun a p q1 => hinv₂ a p q1.2) j y κ₁ h1 m1 d1⟩⟩,
        fun W hW j => ⟨hlk (2 * n + 1) (D.Φi v h) M hsl₁ j W hW, hlk (2 * n + 1) (D'.Φi v h) M hsl₂ j W hW⟩⟩⟩
end fp

end ArtinGaloisProofs.SliceClassKernel
