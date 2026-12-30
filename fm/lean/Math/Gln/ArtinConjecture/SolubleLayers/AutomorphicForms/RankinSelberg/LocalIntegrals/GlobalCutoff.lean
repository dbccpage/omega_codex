import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.CutoffInGroup
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.AdelicBoxes
import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.PlaceEmbedding
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Loc
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {m : ℕ}

theorem global_cut (hc : ConjStd) (hw : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut) {νH : Measure (RamanujanSelberg.G k (m + 1))} (hν : IsHaarOnFixedTimesCentre g νH)
    (E : Finset (places k).V) (βv : (places k).V → RamanujanSelberg.G k (m + 1) → ℝ) (hβ : ∀ v ∈ E, LocCut g v (βv v)) :
    ∃ βI : (InfinitePlace k → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) → ℝ, ∀ β : RamanujanSelberg.G k (m + 1) → ℝ,
      β = (fun y => βI (fun w => cI w y) * (∏ v ∈ E, βv v y) * IntegralOffPlacesIndicator E y) → (∀ y, 0 ≤ β y) ∧ Measurable β ∧
      (∀ C, IsCompact C → IsCompact (closure {y | β y ≠ 0 ∧ ∃ h ∈ FixedTimesCentreSubgroup g (m + 1), ∃ x ∈ C, y = h * x})) ∧
      ∀ y, (∃ h ∈ FixedTimesCentreSubgroup g (m + 1), IntegralOffPlacesIndicator E (h * y) = 1) → ∫ h, β (h * y) ∂νH = 1 := by
  have := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := m + 1)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := m + 1)
  have := hν.2.1
  obtain ⟨_, _, _, _⟩ := AdelicBoxes.inst k (m + 1)
  let P (w : RamanujanSelberg.Pl k) := ∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1
  have hK (y : RamanujanSelberg.G k (m + 1)) : IntegralOffPlacesIndicator E y = if y ∈ AdelicBoxes.int P then 1 else 0 := if_congr Iff.rfl rfl rfl
  obtain ⟨b, hb⟩ := AdelicBoxes.exists_cut (H := FixedTimesCentreSubgroup g (m + 1)) hν.2.2.2 hν.1 hν.2.2.1 (AdelicBoxes.isOpen_int P) AdelicBoxes.continuous_inf E βv
    (fun v hv => (hβ v hv).cont) (fun v hv => (hβ v hv).nonneg)
    (fun v hv => (hβ v hv).mean.imp fun ν h => ⟨h.1, h.2.1.mono fun t ⟨a, b, c⟩ => ⟨a,
      fun w hw => (c w (hw v hv).1 (hw v hv).2).symm ▸ one_mem _, AdelicBoxes.inf_eq_one b, fun u hu ne y => by
        have k (w) (e : w = u.1 ∨ w = conjOf u.1) : cpt w (t * y) = cpt w y := by
          rw [map_mul, c w (fun h => ArtinGaloisProofs.a12_lift.place_disj ne e (.inl h)) fun h => ArtinGaloisProofs.a12_lift.place_disj ne e (.inr h), one_mul]
        exact (hβ u hu).loc _ _ (k _ (.inl rfl)) (k _ (.inr rfl))⟩, h.2.2⟩)
    (AdelicBoxes.lift g hc P) fun C C₁ hC h₁ => by
      have loc (w) : ∃ C', IsCompact C' ∧ (P w → C' ⊆ (RamanujanSelberg.KO w (m + 1) : Set _)) ∧
          ∀ h ∈ FixedTimesCentreSubgroup g (m + 1), ∀ x ∈ C, h * x ∈ AdelicBoxes.int P → (∀ v ∈ E, βv v (h * x) ≠ 0) → cpt w (h * x) ∈ C' := by
        by_cases p : P w
        · exact ⟨RamanujanSelberg.KO w (m + 1), by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact, fun _ => subset_rfl, fun _ _ _ _ h _ => h w p⟩
        obtain ⟨v, hv, e⟩ : ∃ v ∈ E, w = v.1 ∨ w = conjOf v.1 := by by_contra! n; exact p n
        exact ((hβ v hv).proper C hC w e).imp fun _ c => ⟨c.1, fun h => (p h).elim, fun h hh x hx _ n => c.2 h hh x hx (n v hv)⟩
      choose K c i H using loc
      obtain ⟨C', c, h⟩ := AdelicBoxes.exists_compact h₁ c (((Filter.eventually_all_finset E).2 fun v _ =>
        (Filter.eventually_cofinite_ne v.1).and (Filter.eventually_cofinite_ne (conjOf v.1))).mono i)
      exact ⟨C', c, fun y hy x hx u a n => h _ a fun w => H w y hy x hx u n⟩
  refine ⟨Function.extend AdelicBoxes.mats b 0, fun β e => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hb β fun y => by
    rw [e, ← hK, ← AdelicBoxes.mats_injective.extend_apply b 0]; rfl
  exact ⟨h1, h2, h3, fun y ⟨h, hh, e⟩ => h4 y h hh (by simpa [hK] using e)⟩

end ArtinSoluble.X.A12.Loc
