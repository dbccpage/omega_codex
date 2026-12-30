import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SpectralCoefficients
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.DyadicEstimate
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem w0_A3 (hA3 : CompactGroupMomentBounds) (c : Consts) (hk : BaseField k) :
    ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ), Tw.N = 2 * n + 1 → N₀ ≤ Tw.N → (W0 T Tw n gc).A3 c := by
  obtain ⟨N₀, hN₀⟩ := hA3 k k' L K hS T c
  refine ⟨N₀, fun Tw n hN hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hk hN hle
  refine ⟨h1, h2, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, h3, h4, h5⟩
  · show IsProbabilityMeasure (Measure.dirac ()); infer_instance
  · intro l l' _; exact le_rfl
  · exact trivial
  · intros; exact trivial
  · intros; exact trivial
  · intro i l b _
    refine ⟨measurable_from_top, ‖b ()‖, fun o => by cases o; exact le_rfl⟩
  · refine ⟨1, fun i l hl => ⟨?_, ?_⟩⟩
    · show Module.Finite ℂ (⊤ : Submodule ℂ (Unit → ℂ)); infer_instance
    · show ((Module.finrank ℂ (⊤ : Submodule ℂ (Unit → ℂ)) : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + Real.log l) ^ 1
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]
      simp only [Fintype.card_unit, Nat.cast_one, one_mul, pow_one]
      linarith [Real.log_nonneg hl]

variable {T gc}

theorem quadraticExpSeries_eval {B : Places} {X : Type} (l : B.P → X → ℂ) (μ : B.P →₀ ℕ) (x : X) :
    MvPowerSeries.coeff μ (QuadraticExpSeries l) x = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l p x) :=
  (ArtinGalois.MeanValueTheory.basicEstimates_holds.1.2.1 B ℂ).2.2.2.2 X l μ x

theorem mono_single {B : Places} (a : B.P → ℂ) (p : B.P) : mono a (Finsupp.single p 1) = a p := by
  unfold mono; rw [Finsupp.prod_single_index (by simp)]; simp

theorem len_single {B : Places} (p : B.P) : len (Finsupp.single p 1 : B.P →₀ ℕ) = nm p := by
  unfold len; rw [Finsupp.prod_single_index (by simp)]; simp

theorem lenToK {Tw : Tower2 k} {n : ℕ} (i : Fam Tw) (l : ℝ) (hmono : Monotone ((W0 T Tw n gc).LenK i))
    (f : (W0 T Tw n gc).Pt i → ℂ) (hf : f ∈ (W0 T Tw n gc).Len i l) :
    (fun g => f ((), g)) ∈ (W0 T Tw n gc).LenK i l := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l₁, l₂, h1, h2, h12, b, _, h, hh, rfl⟩ := hx
    have e : (fun g => b () * h g) = b () • h := by funext g; simp
    show (fun g => b () * h g) ∈ _
    rw [e]
    refine Submodule.smul_mem _ _ (hmono ?_ hh)
    nlinarith
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem coordinate_mem_lengthFiltration_primeNorm {Tw : Tower2 k} {n : ℕ} (i : Fam Tw) (p : (base T).P) (hp : pl p ∉ (W0 T Tw n gc).S) :
    (W0 T Tw n gc).x i p ∈ (W0 T Tw n gc).LenK i (nm p) := by
  refine Submodule.subset_span ⟨Finsupp.single p 1, fun q hq => ?_, by rw [len_single], ?_⟩
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq; rw [hq]; exact hp
  · funext g; rw [mono_single]

theorem w0_poly (hpl : PlAx) {Tw : Tower2 k} {n : ℕ} {c : Consts} (hA : (W0 T Tw n gc).A3 c) (i : Fam Tw) :
    IsProbabilityMeasure (W0 T Tw n gc).μK ∧ Monotone ((W0 T Tw n gc).LenK i) ∧
    (∀ p g, ‖(W0 T Tw n gc).x i p g‖ ≤ ((W0 T Tw n gc).N : ℝ) + 1) ∧
    (∀ l, ∀ f ∈ (W0 T Tw n gc).LenK i l, Measurable f ∧ ∃ M, ∀ g, ‖f g‖ ≤ M) ∧
    ∀ μ : (base T).P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) →
      cfn (W0 T Tw n gc) i μ ∈ (W0 T Tw n gc).LenK i (len μ) := by
  have hP := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.2.2.1 (base T) c (W0 T Tw n gc) (hpl k) hA
  obtain ⟨hprob, hPi⟩ := hP
  obtain ⟨hmK, _, hx, hK, _, _, hco⟩ := hPi i
  refine ⟨hprob, hmK, fun p g => (hx p g).2, fun l f hf => ⟨(hK l f hf).1, (hK l f hf).2.1⟩, fun μ hμ => ?_⟩
  have hxL : ∀ p : (base T).P, pl p ∉ (W0 T Tw n gc).S → (W0 T Tw n gc).x i p ∈ (W0 T Tw n gc).LenK i (nm p) := by
    intro p hp
    refine Submodule.subset_span ⟨Finsupp.single p 1, fun q hq => ?_, by rw [len_single], ?_⟩
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq; rw [hq]; exact hp
    · funext g; rw [mono_single]
  have hl : ∀ p : (base T).P, pl p ∉ (W0 T Tw n gc).S →
      (fun z : (W0 T Tw n gc).Pt i => (W0 T Tw n gc).x i p z.2) ∈ (W0 T Tw n gc).Len i (nm p) :=
    fun p hp => (hK _ _ (hxL p hp)).2.2.2.1
  have := lenToK i _ hmK _ (hco _ hl μ hμ)
  convert this using 1
  funext g
  simp only [cfn]
  rw [quadraticExpSeries_eval]

end ArtinGaloisProofs.SpectralSideMean
