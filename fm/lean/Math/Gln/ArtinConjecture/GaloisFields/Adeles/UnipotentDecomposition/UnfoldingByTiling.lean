import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.UnfoldingNonnegative
import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.MiddleBlockStabiliser
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RationalBoxUnfolding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces

theorem boxMeasure_eq_restrict_prod_pi {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (D : Set (RamanujanSelberg.Ad k)) :
    fundamentalBoxMeasure g N r D = (νX g N r).restrict ((Set.univ.pi fun _ => D) ×ˢ (Set.univ.pi fun _ => D)) := by
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  unfold fundamentalBoxMeasure νX; rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi, Measure.prod_restrict]

theorem boxUnfoldingLintegral_of (h1 : UnfoldingBoxTiling) (h2 : MidHaar) (h3 : UnfoldingStabilizerDomain) : BoxUnfoldingLintegral := by
  intro k _ _ g N r hr hN hc D hD φ hφ hm
  obtain ⟨T, hTy, hisTempered, hsum⟩ := h1 k g N r hr hN D hD
  obtain ⟨e, ν, Dm, he, hp, hfd, hν1, hμU⟩ := h2 k g (N - 2 * r) (by omega) hc
  obtain ⟨E, hEm, hE1, hEφ⟩ := h3 k g N r hr hN hc e ν Dm he hp hfd hν1 hμU
  have hinvφ : ∀ w : Matrix (Fin N) (Fin N) k, IsInUnipotentStabiliser (cmComplexConjugation k) N r w → ∀ Y, φ (gQ w * Y) = φ Y :=
    fun w hw Y => hφ _ (adelicStabiliser_rationalUnitriangular g hw) Y
  let F : UnipotentSliceQuotient k N r × MiddleBlockStabiliser k N r → UnipotentSlicePoints k N r := fun p => ⟨p.2.1 * p.1.out.1, blockShape_stabiliser_mul p.2.2 p.1.out.2⟩
  have hFq : ∀ p : UnipotentSliceQuotient k N r × MiddleBlockStabiliser k N r, (Quot.mk _ (F p) : UnipotentSliceQuotient k N r) = p.1 := by
    intro p
    conv_rhs => rw [← Quot.out_eq p.1]
    exact (Quot.sound ⟨p.2.1, p.2.2, rfl⟩).symm
  have hFb : Function.Bijective F := by
    refine ⟨fun p p' h => ?_, fun γ => ?_⟩
    · have hq : p.1 = p'.1 := by rw [← hFq p, ← hFq p', h]
      obtain ⟨q, w⟩ := p
      obtain ⟨q', w'⟩ := p'
      simp only at hq
      subst hq
      have h' : w.1 * q.out.1 = w'.1 * q.out.1 := congrArg Subtype.val h
      have hu : IsUnit q.out.1 := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular (fun i j hij => q.out.2.1.2 i j hij)]
        simp [q.out.2.1.1]
      rw [hu.mul_left_inj] at h'
      exact Prod.ext rfl (Subtype.ext h')
    · set q : UnipotentSliceQuotient k N r := Quot.mk _ γ
      have hq : Relation.EqvGen _ q.out γ := Quot.eqvGen_exact (by rw [Quot.out_eq])
      obtain ⟨w, hw, e'⟩ := orbit hq
      exact ⟨(q, ⟨w, hw⟩), Subtype.ext e'.symm⟩
  have hγ : ∀ (p : UnipotentSliceQuotient k N r × MiddleBlockStabiliser k N r) (Y : RamanujanSelberg.G k N), gQ (F p).1 * Y = gQ p.2.1 * (gQ p.1.out.1 * Y) := by
    intro p Y
    show gQ (p.2.1 * p.1.out.1) * Y = _
    rw [rationalUnitriangular_mul p.2.2.1.1 p.1.out.2.1, mul_assoc]
  have hmγ : ∀ γ : UnipotentSlicePoints k N r, AEMeasurable (fun c => φ (gQ γ.1 * yfull N r c)) (fundamentalBoxMeasure g N r D) := by
    intro γ
    obtain ⟨p, rfl⟩ := hFb.2 γ
    simp_rw [hγ, hinvφ p.2.1 p.2.2]
    exact hm p.1
  have hmX : AEMeasurable (fun c => φ (yfull N r c)) (νX g N r) := by
    rw [hsum, aemeasurable_sum_measure_iff]
    intro γ
    rw [aemeasurable_map_equiv_iff]
    have : ((fun c => φ (yfull N r c)) ∘ T γ) = fun c => φ (gQ γ.1 * yfull N r c) := by
      funext c; simp [hTy]
    rw [this]; exact hmγ γ
  obtain ⟨hAE, hint⟩ := hEφ φ hφ hmX
  refine ⟨hAE, ?_⟩
  rw [← hint]
  have hR : ∫⁻ c, E.indicator φ (yfull N r c) ∂(νX g N r) =
      ∑' γ : UnipotentSlicePoints k N r, ∫⁻ c, E.indicator φ (gQ γ.1 * yfull N r c) ∂(fundamentalBoxMeasure g N r D) := by
    conv_lhs => rw [hsum]
    rw [lintegral_sum_measure]
    congr 1; funext γ
    rw [lintegral_map_equiv]
    simp [hTy]
  rw [hR, lintegral_tsum (fun q => hm q), ← (Equiv.ofBijective F hFb).tsum_eq, ENNReal.tsum_prod']
  congr 1; funext q
  simp only [Equiv.ofBijective_apply]
  have hind : ∀ (w : MiddleBlockStabiliser k N r) (c : YCo k N r), E.indicator φ (gQ (F (q, w)).1 * yfull N r c) =
      E.indicator (fun _ => (1 : ℝ≥0∞)) (gQ w.1 * (gQ q.out.1 * yfull N r c)) * φ (gQ q.out.1 * yfull N r c) := by
    intro w c
    rw [hγ]
    by_cases hx : gQ w.1 * (gQ q.out.1 * yfull N r c) ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul, hinvφ w.1 w.2]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  simp_rw [hind]
  have hmeas : ∀ w : MiddleBlockStabiliser k N r, AEMeasurable (fun c => E.indicator (fun _ => (1 : ℝ≥0∞))
      (gQ w.1 * (gQ q.out.1 * yfull N r c)) * φ (gQ q.out.1 * yfull N r c)) (fundamentalBoxMeasure g N r D) := by
    intro w
    refine AEMeasurable.mul ?_ (hm q)
    have hS : NullMeasurableSet (T (F (q, w)) ⁻¹' (yfull N r ⁻¹' E)) (νX g N r) :=
      hEm.preimage (hisTempered (F (q, w))).quasiMeasurePreserving
    have hS' : NullMeasurableSet (T (F (q, w)) ⁻¹' (yfull N r ⁻¹' E)) (fundamentalBoxMeasure g N r D) := by
      rw [boxMeasure_eq_restrict_prod_pi]; exact NullMeasurableSet.mono hS Measure.restrict_le_self
    have : (fun c => E.indicator (fun _ => (1 : ℝ≥0∞)) (gQ w.1 * (gQ q.out.1 * yfull N r c))) =
        (T (F (q, w)) ⁻¹' (yfull N r ⁻¹' E)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext c
      simp only [Set.indicator, Set.mem_preimage, hTy, hγ]
    rw [this]
    exact aemeasurable_const.indicator₀ hS'
  rw [← lintegral_tsum hmeas]
  symm
  refine lintegral_congr_ae ?_
  have hae := (hisTempered q.out).quasiMeasurePreserving.ae hE1
  rw [boxMeasure_eq_restrict_prod_pi]
  filter_upwards [ae_restrict_of_ae hae] with c hc
  rw [hTy] at hc
  rw [ENNReal.tsum_mul_right, hc, one_mul]

end ArtinGaloisProofs.RationalBoxUnfolding
