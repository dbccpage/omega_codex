import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitConvergence.SeriesContinuity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitConvergence.CompactCover
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitConvergence.RationalInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerCoefficientLinear
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.OrbitalConvergence
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N : ℕ}

structure Hyp (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) : Prop where
  pos : 0 < N
  cont : ∀ s : g.RationalSymmetricSpaceModCenter N, Continuous fun y => Φ (g.act s.out.1.1 y)
  maj : ∀ C : Set (RamanujanSelberg.G k N), IsCompact C →
    ∃ w : g.RationalSymmetricSpaceModCenter N → ℝ, Summable w ∧ ∀ s y, y ∈ C → ‖Φ (g.act s.out.1.1 y)‖ ≤ w s
  cen : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
    Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s
  hc : ∀ x, g.c (g.c x) = x
  hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c

variable {Φ : RamanujanSelberg.G k N → ℂ}

theorem summable_norm_orbit (H : Hyp g N Φ) (y : RamanujanSelberg.G k N) : Summable fun s : g.RationalSymmetricSpaceModCenter N => ‖Φ (g.act s.out.1.1 y)‖ := by
  obtain ⟨w, hw, hb⟩ := H.maj {y} isCompact_singleton
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => hb s y rfl) hw

theorem exists_majorant_compact_unipotent (H : Hyp g N Φ) (c : RamanujanSelberg.G k N) (C : Set (AdelicUpperUnipotent k N)) (hC : IsCompact C) :
    ∃ w : g.RationalSymmetricSpaceModCenter N → ℝ, Summable w ∧ ∀ s (u : AdelicUpperUnipotent k N), u ∈ C → ‖Φ (g.act s.out.1.1 (u.1 * c))‖ ≤ w s := by
  obtain ⟨w, hw, hb⟩ := H.maj ((fun u : AdelicUpperUnipotent k N => u.1 * c) '' C)
    (hC.image (continuous_subtype_val.mul continuous_const))
  exact ⟨w, hw, fun s u hu => hb s _ ⟨u, hu, rfl⟩⟩

theorem continuous_tsum_norm_act_unipotent (H : Hyp g N Φ) (c : RamanujanSelberg.G k N) :
    Continuous fun u : AdelicUpperUnipotent k N => ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 (u.1 * c))‖ := by
  haveI := ArtinGaloisProofs.a12_unimod.lcU (k := k) (r := N)
  refine cont_tsum _ (fun s => ((H.cont s).comp (continuous_subtype_val.mul continuous_const)).norm) ?_
  intro C hC
  obtain ⟨w, hw, hb⟩ := exists_majorant_compact_unipotent H c C hC
  exact ⟨w, hw, fun s u hu => by rw [norm_norm]; exact hb s u hu⟩

theorem continuous_partial_tsum_act_unipotent (H : Hyp g N Φ) (c : RamanujanSelberg.G k N) (A : Set (g.RationalSymmetricSpaceModCenter N)) :
    Continuous fun u : AdelicUpperUnipotent k N => ∑' s : A, Φ (g.act s.1.out.1.1 (u.1 * c)) := by
  haveI := ArtinGaloisProofs.a12_unimod.lcU (k := k) (r := N)
  refine cont_tsum _ (fun s => (H.cont s.1).comp (continuous_subtype_val.mul continuous_const)) ?_
  intro C hC
  obtain ⟨w, hw, hb⟩ := exists_majorant_compact_unipotent H c C hC
  exact ⟨fun s => w s.1, hw.subtype A, fun s u hu => hb s.1 u hu⟩

theorem th_cont (H : Hyp g N Φ) (c : RamanujanSelberg.G k N) :
    Continuous fun u : AdelicUpperUnipotent k N => ∑' s : g.RationalSymmetricSpaceModCenter N, Φ (g.act s.out.1.1 (u.1 * c)) := by
  haveI := ArtinGaloisProofs.a12_unimod.lcU (k := k) (r := N)
  refine cont_tsum _ (fun s => (H.cont s).comp (continuous_subtype_val.mul continuous_const)) ?_
  intro C hC
  exact exists_majorant_compact_unipotent H c C hC

theorem integrableOn_tsum_norm_act_unipotent (H : Hyp g N Φ) (c : RamanujanSelberg.G k N) :
    IntegrableOn (fun u : AdelicUpperUnipotent k N => ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 (u.1 * c))‖) (g.Z N).DU (g.Z N).μU := by
  haveI := ArtinGaloisProofs.SpectralMeasureMeasurability.bsU (k := k) (r := N)
  haveI := ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular (k := k) (r := N)
  haveI := (g.Z N).hU
  haveI : (g.Z N).μU.IsMulLeftInvariant := (g.Z N).hU.toIsMulLeftInvariant
  haveI : SMulInvariantMeasure (AdelicUpperUnipotent k N) (AdelicUpperUnipotent k N) (g.Z N).μU :=
    Measure.IsMulLeftInvariant.smulInvariantMeasure
  haveI : SMulInvariantMeasure (↥((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N))) (AdelicUpperUnipotent k N) (g.Z N).μU :=
    Subgroup.smulInvariantMeasure _
  haveI : MeasurableConstSMul (AdelicUpperUnipotent k N) (AdelicUpperUnipotent k N) := inferInstance
  haveI : MeasurableConstSMul (↥((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N))) (AdelicUpperUnipotent k N) :=
    Subgroup.instMeasurableConstSMul _
  refine ⟨(continuous_tsum_norm_act_unipotent H c).aestronglyMeasurable, ?_⟩
  obtain ⟨C, hC, hDC⟩ := GT.San.D0_compact (K := k)
  have hK := isCompact_unipotentEntriesIn (N := N) hC
  obtain ⟨w, hw, hb⟩ := exists_majorant_compact_unipotent H c _ hK
  have e : ∀ u : AdelicUpperUnipotent k N, ‖∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 (u.1 * c))‖‖ₑ = AbsoluteOrbitSum g Φ (u.1 * c) := by
    intro u
    rw [Real.enorm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (summable_norm_orbit H _)]
    rfl
  show ∫⁻ u, ‖∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 (u.1 * c))‖‖ₑ ∂((g.Z N).μU.restrict (g.Z N).DU) < ⊤
  simp_rw [e]
  refine lint_lt_top_of_cover (G := (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (g.Z N).fdU (UnipotentEntriesIn C)
    hK.measurableSet hK.measure_lt_top ?_ (fun u => AbsoluteOrbitSum g Φ (u.1 * c)) ?_
    (ENNReal.ofReal (∑' s, |w s|)) ENNReal.ofReal_lt_top ?_
  · intro u
    obtain ⟨h, hh⟩ := cover (N := N) u
    exact ⟨h, fun i j hij => hDC (hh i j hij)⟩
  · intro h u
    show AbsoluteOrbitSum g Φ (h.1.1 * u.1 * c) = AbsoluteOrbitSum g Φ (u.1 * c)
    rw [mul_assoc]
    exact Fe_rational_mul_eq g H.hconj H.pos H.cen H.hc (Subgroup.mem_subgroupOf.1 h.2) _
  · intro u hu
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hw.abs]
    exact ENNReal.tsum_le_tsum fun s => ENNReal.ofReal_le_ofReal ((hb s u hu).trans (le_abs_self _))

theorem chi_norm (u : AdelicUpperUnipotent k N) : ‖((g.Z N).χ u.1)⁻¹‖ = 1 := by
  rw [norm_inv, Fix.χ, Circle.norm_coe, inv_one]

theorem chi_ne (u : AdelicUpperUnipotent k N) : (g.Z N).χ u.1 ≠ 0 := by
  intro h
  have := chi_norm (g := g) u
  rw [h, _root_.inv_zero, norm_zero] at this
  exact zero_ne_one this

theorem chi_inv_cont : Continuous fun u : AdelicUpperUnipotent k N => ((g.Z N).χ u.1)⁻¹ :=
  (ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont (g.Z N)).inv₀ fun u => chi_ne u

theorem th_int (H : Hyp g N Φ) (c : RamanujanSelberg.G k N) :
    IntegrableOn (fun u : AdelicUpperUnipotent k N => (∑' s : g.RationalSymmetricSpaceModCenter N, Φ (g.act s.out.1.1 (u.1 * c))) * ((g.Z N).χ u.1)⁻¹)
      (g.Z N).DU (g.Z N).μU := by
  haveI := ArtinGaloisProofs.SpectralMeasureMeasurability.bsU (k := k) (r := N)
  refine Integrable.mono' (integrableOn_tsum_norm_act_unipotent H c) ((th_cont H c).mul chi_inv_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, chi_norm, mul_one]
  exact norm_tsum_le_tsum_norm (summable_norm_orbit H _)

end ArtinGaloisProofs.OrbitalConvergence
