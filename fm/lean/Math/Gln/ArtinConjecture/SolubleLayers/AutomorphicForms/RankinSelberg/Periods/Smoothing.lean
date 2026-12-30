import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Smoothing
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.WhittakerCoefficients
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}

open scoped Matrix.Norms.Operator in
theorem exists_kernel (ν : Measure (ArchimedeanGL₃ L n)) [ν.IsHaarMeasure] {j : ArchimedeanGL₃ L n →* G L n} (hj : ∀ h, j h = (h, 1)) (V) (hV : V ∈ 𝓝 (1 : ArchimedeanGL₃ L n)) :
    ∃ a, Norm.Ker ν a ∧ (∀ φ : G L n → ℂ, RamanujanSelberg.Cb φ → (∃ U : Subgroup (GF L n), IsOpen (U : Set (GF L n)) ∧ RankinSelbergTheory.Fix U φ) →
      RankinSelbergTheory.IsSmoothBoundedCuspidal (Norm.smooth ν j a φ)) ∧ ∀ h, a h ≠ 0 → h ∈ V := by
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  obtain ⟨a, t, a0, a1, s⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP L) (CP L) n) ν hV
  have cc := RankinSelbergTheory.S1.tcc t
  have cs := RankinSelbergTheory.S1.tcs t
  refine ⟨fun g => a (RankinSelbergTheory.rI g), ⟨cc, cs, fun g => a0 (RankinSelbergTheory.rI g), a1⟩, ?_, s⟩
  rintro φ h ⟨U, o, fx⟩
  obtain ⟨B, b⟩ := h.bdd
  have sc := Norm.sc_of_bdd ν (Norm.cuspFunction_of_cb h) b o fx t
  unfold Norm.smooth
  simpa only [hj] using sc

set_option synthInstance.maxHeartbeats 200000 in
variable (L n) in
theorem exists_smoothing : ∃ T : ℕ → Op L (n + 1), (∀ m (c : ℂ) f, T m (c • f) = c • T m f) ∧ ∀ φ : G L (n + 1) → ℂ, RamanujanSelberg.Cb φ →
    (∃ U : Subgroup (GF L (n + 1)), IsOpen (U : Set (GF L (n + 1))) ∧ RankinSelbergTheory.Fix U φ) →
    (∀ m, RankinSelbergTheory.IsSmoothBoundedCuspidal (RankinSelbergTheory.lift (T m) φ)) ∧ (∀ m χ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ → PartialWhittakerCoefficient χ 1 (RankinSelbergTheory.lift (T m) φ) = RankinSelbergTheory.lift (T m) (PartialWhittakerCoefficient χ 1 φ)) ∧
    (∀ z, (∀ g, φ (z * g) = φ g) → ∀ m g, RankinSelbergTheory.lift (T m) φ (z * g) = RankinSelbergTheory.lift (T m) φ g) ∧
    (∃ C, ∀ m g, ‖RankinSelbergTheory.lift (T m) φ g‖ ≤ C) ∧ ∀ g, Tendsto (fun m => RankinSelbergTheory.lift (T m) φ g) atTop (𝓝 (φ g)) := by
  obtain ⟨ν, _⟩ : ∃ ν : Measure (ArchimedeanGL₃ L (n + 1)), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨j, hj⟩ : ∃ j : ArchimedeanGL₃ L (n + 1) →* G L (n + 1), ∀ h, j h = (h, 1) := ⟨MonoidHom.inl _ _, fun _ => rfl⟩
  have cj : Continuous j := (Continuous.prodMk_left (1 : GF L (n + 1))).congr fun h => (hj h).symm
  obtain ⟨a, k, -, lim⟩ := Norm.exists_seq (φ := fun _ => 1) j (exists_kernel ν hj) cj continuous_const fun h => one_ne_zero (congrFun h 1)
  have e (m) (φ : G L (n + 1) → ℂ) : RankinSelbergTheory.lift (fun f g => ∫ h, a m h * f (g * h) ∂ν) φ = Norm.smooth ν j (a m) φ := by
    funext ⟨g, r⟩; simp only [RankinSelbergTheory.lift, Norm.smooth, hj, Prod.mk_mul_mk, mul_one]
  refine ⟨fun m f g => ∫ h, a m h * f (g * h) ∂ν, fun m c f => ?_, fun φ h lev => ?_⟩
  · funext g; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
  obtain ⟨B, b⟩ := h.bdd
  simp only [e]
  refine ⟨fun m => (k m).2.1 φ h lev, fun m χ ps => (k m).1.wk cj ps h.cont b, fun z hz m g => by simp only [Norm.smooth, mul_assoc, hz],
    ⟨B, fun m g => (k m).1.norm_le fun _ _ => b _⟩, fun g => ?_⟩
  simpa only [map_one, one_mul, mul_one, Norm.smooth] using lim (fun x => φ (g * j x)) (h.cont.comp (continuous_const.mul cj)) 1

end ArtinSoluble.X.A12.Per
