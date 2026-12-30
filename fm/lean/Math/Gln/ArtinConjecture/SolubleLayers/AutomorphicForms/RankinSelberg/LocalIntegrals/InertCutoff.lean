import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.LocalConjugation
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.InertSymmetricSpace
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.TwistedAction
import Gln.ArtinConjecture.GaloisFields.Adeles.MatrixComponents.Extensionality
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Loc
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {m : ℕ}

theorem Inert.jFin_cont {N : ℕ} (w : RamanujanSelberg.Pl k) : Continuous (RamanujanSelberg.finitePlaceEmbedding w : _ →* RamanujanSelberg.G k N) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  exact (e.symm.continuous.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w)).congr fun g => e.symm_apply_eq.2 ((RamanujanSelberg.isoB k N e he).2.1 _ _).symm

set_option maxHeartbeats 800000 in
theorem inert_cut (hc : ConjStd) (hw : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut) {μw} (hμ : LocHaar (k := k) (N := m + 1) μw) (v : (places k).V)
    (h : ¬ (places k).split v) : ∃ (β : RamanujanSelberg.G k (m + 1) → ℝ) (κ : ℂ), LocCut g v β ∧ ∀ f : (g.Qi v h).BorelMatrixSpace (m + 1) → ℂ,
      productMeasureIntegralAbovePlace μw v (fun y => (β y : ℂ) * f (cpt (g.Qi v h).w (g.act 1 y)).val) = κ * ∫ s, f s ∂nμ (g.Qi v h) m := by
  have vw := (g.hi v h).1
  simp only [productMeasureIntegralAbovePlace, if_neg h]
  generalize g.Qi v h = Q at vw ⊢
  obtain ⟨w, ch⟩ := v
  obtain rfl : Q.w = w := vw
  replace h : conjOf Q.w = Q.w := not_not.1 h
  let σ : Q.w.adicCompletion k →+* Q.w.adicCompletion k := Q.σ.toRingHom
  have ext : ∀ a : k, σ (algebraMap k _ a) = algebraMap k _ (g.G.c.σ a) := Q.ext
  have cσ : Continuous σ := Q.cont
  have inv : ∀ z, σ (σ z) = z := fun z => (Q.w.denseRange_algebraMap k).induction_on z (isClosed_eq (cσ.comp cσ) continuous_id) fun a => by
    rw [ext, ext, g.hG, g.hG, IsCMField.complexConj_apply_apply]
  have := (hμ Q.w).1
  have : CharZero (Q.w.adicCompletion k) := Algebra.charZero_of_charZero k _
  have : ProperSpace (Q.w.adicCompletion k) :=
    let _ := Valued.toNontriviallyNormedField (Q.w.adicCompletion k) (WithZero (Multiplicative ℤ)); .of_locallyCompactSpace (Q.w.adicCompletion k)
  let _ := borel (Matrix (Fin (m + 1)) (Fin (m + 1)) (Q.w.adicCompletion k))
  have : BorelSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) (Q.w.adicCompletion k)) := ⟨rfl⟩
  obtain ⟨β, cβ, β0, ⟨ν, _, mean⟩, pr, ex, un⟩ := Inert.exists_cut cσ inv
    ⟨algebraMap k _ g.G.δ, (map_ne_zero _).2 g.G.δne, by rw [ext, g.G.δσ, map_neg]⟩ hw (μw Q.w)
  replace ex : ∃ μ : Measure (Q.BorelMatrixSpace (m + 1)), Q.SMeas μ ∧ μ {s | Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1} = 1 := ex
  obtain ⟨κ, e⟩ := un (nμ Q m) (by rw [show nμ Q m = ex.choose from dif_pos ex]; exact ex.choose_spec)
  have bar : ∀ y : RamanujanSelberg.G k (m + 1), (cpt Q.w (g.bar y)).1 = (cpt Q.w y).1.map σ := Bar.cpt_inert g Q hc h
  have cc : Continuous (cpt (N := m + 1) Q.w) := Continuous.units_map _ (continuous_id.matrix_map ((RestrictedProduct.continuous_eval Q.w).comp continuous_snd))
  have cj := ArtinGaloisProofs.InertOutsideComparison.cpt_jFin_same (N := m + 1) Q.w
  refine ⟨fun y => β (cpt Q.w y), κ, ⟨fun _ _ e _ => congrArg β e, fun _ => β0 _, cβ.comp cc, fun C hC w e => ?_, ?_⟩, fun f => ?_⟩
  · obtain rfl : w = Q.w := e.elim id (·.trans h)
    obtain ⟨C', c, H⟩ := pr _ ((isCompact_closedBall (0 : Q.w.adicCompletion k) 1).smul_set ((hC.image cc).image (Inert.cont_pi cσ)))
    refine ⟨C', c, fun t mt x mx n => H _ n ?_⟩
    obtain ⟨t, (ht : g.bar t = t), z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 mt
    obtain ⟨z, rfl⟩ := Matrix.GeneralLinearGroup.center_eq_range_scalar.le hz
    obtain ⟨u, e⟩ : ∃ u, cpt Q.w (Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) z) = Matrix.GeneralLinearGroup.scalar _ u :=
      ⟨_, Matrix.GeneralLinearGroup.map_scalar _ z⟩
    rw [mul_assoc, map_mul, map_mul, e, Inert.pi_mul ⟨_, Units.ext ((bar t).symm.trans (by rw [ht]; rfl))⟩, Inert.pi_scalar]
    exact Set.smul_mem_smul (mem_closedBall_zero_iff.2 (Inert.norm_le cσ inv _)) ⟨_, ⟨x, mx, rfl⟩, rfl⟩
  · have em := ((Function.LeftInverse.isClosedEmbedding cj cc (Inert.jFin_cont _)).comp (Inert.closed_fix cσ).isClosedEmbedding_subtypeVal).measurableEmbedding
    replace em : MeasurableEmbedding fun t : Inert.fix σ m => (RamanujanSelberg.finitePlaceEmbedding Q.w t.1 : RamanujanSelberg.G k (m + 1)) := em
    refine ⟨ν.map fun t : Inert.fix σ m => (RamanujanSelberg.finitePlaceEmbedding Q.w t.1 : RamanujanSelberg.G k (m + 1)), inferInstance, ?_, fun y => ?_⟩
    · rw [em.ae_map_iff]
      refine .of_forall fun t => ⟨Subgroup.mem_sup_left ?_, fun w => ?_, fun w n _ => ?_⟩
      · exact Bar.jFin_inert g Q hc h (a := t.1) (b := t.1) (congrArg Units.val t.2)
      · exact ArtinGaloisProofs.EulerFactorizationComponents.infiniteComponent_localInclusion w Q.w t.1
      · exact ArtinGaloisProofs.InertOutsideComparison.cpt_jFin_ne (w := Q.w) n t.1
    simp only [em.lintegral_map, map_mul, map_inv, cj]; exact mean _
  · refine Eq.trans ?_ (e f)
    simp only [GlobalChoices.act, map_mul, map_inv, mul_one, Units.val_mul, bar, cj, Inert.pi]

end ArtinSoluble.X.A12.Loc
