import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.L1Bound
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceMeasureTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Smoothness
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.PointwiseBound
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.Integrability
import Gln.ArtinConjecture.GaloisFields.Adeles.Fubini.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

def SliceDerivativeMajorant : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∀ K : ℝ,
  ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∃ R : ℕ, 0 < R ∧ (R : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
        ∀ a, ‖der d (slice g _ r (Φa * Φf) M t) a‖ ≤
          C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M) * SliceArchWeight K a * (if a ∈ SliceBoundedDenominatorSet R then 1 else 0)

def PoincareL2NormBound : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 1 ≤ r →
  ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ, ∀ (R : ℕ) (c : ℝ) (f : RamanujanSelberg.G k r → ℂ), 0 < R →
    (∀ a, ‖f a‖ ≤ c * SliceArchWeight K a * (if a ∈ SliceBoundedDenominatorSet R then 1 else 0)) →
    AEStronglyMeasurable (Z.P f) (Z.μ.restrict Z.D) →
    eLpNorm (Z.P f) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal (C * c * (R : ℝ) ^ O)

def UnipotentStrongApproximation : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ), ∃ B : ℝ, ∀ u : AdelicUpperUnipotent k r, ∃ γ : RationalGeneralLinear k r,
  (∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)) ≤ B ∧ ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)⁻¹) ≤ B) ∧
    γ.1 * u.1 ∈ SliceBoundedDenominatorSet 1

def RationalPointWeightCount : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ), 1 ≤ r → ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ,
  ∀ R : ℕ, 0 < R → ∀ x : RamanujanSelberg.G k r,
    ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceArchWeight K (a.1 * x) * (if a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0)) ≤ ENNReal.ofReal (C * (R : ℝ) ^ O)

def AdelicWeightL1Bound : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 1 ≤ r → ∃ K₀ O : ℝ, ∀ K ≥ K₀,
  ∃ C : ℝ, ∀ R : ℕ, 0 < R →
    ∫⁻ y, ENNReal.ofReal (SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then 1 else 0)) ∂Z.μ ≤ ENNReal.ofReal (C * (R : ℝ) ^ O)

lemma sliceArchWeight_nonneg₂ {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (K : ℝ) (a : RamanujanSelberg.G k r) : 0 ≤ SliceArchWeight K a :=
  Finset.prod_nonneg fun w _ => Real.rpow_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)) _

theorem aestronglyMeasurable_lintegral_tsum {G U ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace U]
    {mG : MeasurableSpace G} {mU : MeasurableSpace U} (ν : Measure U) (μ : Measure G)
    (hG : BorelSpace G) (hU : BorelSpace U) (hS : SecondCountableTopology G) (hι : Countable ι)
    (hν : ν Set.univ < ⊤) (F : G → ENNReal) (hF : Measurable F) (i : U → G) (hi : Continuous i) (j : ι → G) :
    AEStronglyMeasurable (fun x => ∫⁻ u, ∑' a, F ((i u)⁻¹ * j a * x) ∂ν) μ := by
  have : IsFiniteMeasure ν := ⟨hν⟩
  have h : Measurable fun p : G × U => ∑' a, F ((i p.2)⁻¹ * j a * p.1) :=
    Measurable.tsum fun a => hF.comp (Continuous.measurable (by fun_prop))
  exact h.lintegral_prod_right'.aestronglyMeasurable

theorem aestronglyMeasurable_of_eq_continuous {G : Type} [TopologicalSpace G] {mG : MeasurableSpace G} (μ : Measure G) (hG : BorelSpace G)
    {f g : G → ℂ} (h : g = f) (hg : Continuous g) : AEStronglyMeasurable f μ :=
  h ▸ hg.measurable.aestronglyMeasurable

theorem secondCountableTopology_generalLinearGroup {A : Type} [CommRing A] [TopologicalSpace A] (r : ℕ) (h : SecondCountableTopology A) :
    SecondCountableTopology (GL (Fin r) A) := by
  have : SecondCountableTopology (Matrix (Fin r) (Fin r) A) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → A))
  have : SecondCountableTopology (Matrix (Fin r) (Fin r) A)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin r) (Fin r) A)).symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem secondCountableTopology_adelicGL {k : Type} [Field k] [NumberField k] {r : ℕ} : SecondCountableTopology (RamanujanSelberg.G k r) := by
  have hA : SecondCountableTopology (RamanujanSelberg.Ad k) := by
    first | infer_instance | exact (GT.San.Xi (K := k)).secondCountableTopology
  first | exact secondCountableTopology_generalLinearGroup r hA | infer_instance

theorem sliceL2Bound_of_majorant (hM : SliceDerivativeMajorant) (hC : PoincareL2NormBound) (hDer : ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.XSlDer) : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SliceDerivativeL2BoundOfUnimodular := by
  intro U CS k _ _ g n hBF
  have key : ∀ r : ℕ, ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ, 1 ≤ r → ∀ (R : ℕ) (c : ℝ) (f : RamanujanSelberg.G k r → ℂ), 0 < R →
      (∀ a, ‖f a‖ ≤ c * SliceArchWeight K a * (if a ∈ SliceBoundedDenominatorSet R then 1 else 0)) →
      AEStronglyMeasurable ((g.Z r).P f) ((g.Z r).μ.restrict (g.Z r).D) →
      eLpNorm ((g.Z r).P f) 2 ((g.Z r).μ.restrict (g.Z r).D) ≤ ENNReal.ofReal (C * c * (R : ℝ) ^ O) := by
    intro r
    by_cases hr : 1 ≤ r
    · obtain ⟨K₀, O, h⟩ := hC U k r (g.Z r) hr
      exact ⟨K₀, O, fun K hK => let ⟨C, hC'⟩ := h K hK; ⟨C, fun _ => hC'⟩⟩
    · exact ⟨0, 0, fun K _ => ⟨0, fun h => absurd h hr⟩⟩
  choose Kf Of hKO using key
  set K : ℝ := ∑ r ∈ Finset.range (n + 1), |Kf r| with hKdef
  set O : ℝ := ∑ r ∈ Finset.range (n + 1), |Of r| with hOdef
  have hKr : ∀ r ≤ n, K ≥ Kf r := fun r hr =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |Kf r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hOr : ∀ r ≤ n, Of r ≤ O := fun r hr =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |Of r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hO0 : 0 ≤ O := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have cex : ∀ r : ℕ, ∃ C : ℝ, r ≤ n → 1 ≤ r → ∀ (R : ℕ) (c : ℝ) (f : RamanujanSelberg.G k r → ℂ), 0 < R →
      (∀ a, ‖f a‖ ≤ c * SliceArchWeight K a * (if a ∈ SliceBoundedDenominatorSet R then 1 else 0)) →
      AEStronglyMeasurable ((g.Z r).P f) ((g.Z r).μ.restrict (g.Z r).D) →
      eLpNorm ((g.Z r).P f) 2 ((g.Z r).μ.restrict (g.Z r).D) ≤ ENNReal.ofReal (C * c * (R : ℝ) ^ Of r) := by
    intro r
    by_cases hr : r ≤ n
    · obtain ⟨C, hC'⟩ := hKO r K (hKr r hr)
      exact ⟨C, fun _ => hC'⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Cf hCf using cex
  set Cs : ℝ := ∑ r ∈ Finset.range (n + 1), |Cf r| with hCsdef
  have hCr : ∀ r ≤ n, |Cf r| ≤ Cs := fun r hr =>
    Finset.single_le_sum (f := fun r => |Cf r|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  obtain ⟨O', M₁, hM1⟩ := hM k g n hBF K
  obtain ⟨M₂, hD1⟩ := hDer U CS k g n hBF
  refine ⟨O' + O' * O, max M₁ M₂, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hM1 M₀ (le_of_max_le_left hM₀)
  obtain ⟨κ₁, hκ₁⟩ := hD1 M₀ (le_of_max_le_right hM₀)
  refine ⟨max κ₀ κ₁, fun κ hκ' l Φa hA M h1 h2 j hj => ?_⟩
  obtain ⟨CA, hCA⟩ := hκ κ (le_of_max_le_left hκ') l Φa hA M h1 h2 j hj
  obtain ⟨CD, hCD⟩ := hκ₁ κ (le_of_max_le_right hκ') l Φa hA M h1 h2 j hj
  refine ⟨Cs * CA * CA ^ O, fun Φf B Lv y hB1 hinv hS r hr t ht d hd => ?_⟩
  obtain ⟨R, hR0, hRle, hpt⟩ := hCA Φf B Lv y hB1 hinv hS r hr t ht d hd
  have hr' := Finset.mem_Icc.1 hr
  have hDd := hCD Φf B Lv y hB1 hinv hS r hr t ht d hd
  have hE := hCf r hr'.2 hr'.1 R (CA * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M)) _ hR0 hpt
    (aestronglyMeasurable_of_eq_continuous ((g.Z r).μ.restrict (g.Z r).D) ⟨rfl⟩ hDd.1 hDd.2.1)
  clear hDd hCD hκ₁ hD1
  refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
  set X : ℝ := Lv * max 1 t.Q with hXdef
  have hLv : (1 : ℝ) ≤ Lv := by exact_mod_cast hS.pos
  have hX1 : 1 ≤ X := by
    have := le_max_left (1 : ℝ) t.Q
    nlinarith
  have hX0 : 0 < X := by linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hXO : 0 < X ^ O' := Real.rpow_pos_of_pos hX0 _
  have hCA0 : 0 < CA := by
    by_contra hneg
    have : CA * X ^ O' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hneg) hXO.le
    linarith
  have hQ0 : 0 ≤ t.Q := by
    unfold ValuationSlice.Q
    exact Finset.prod_nonneg fun v _ => zpow_nonneg (by unfold RamanujanSelberg.q; positivity) _
  have hQM : 0 ≤ t.Q ^ (-M) := Real.rpow_nonneg hQ0 _
  have hc0 : 0 ≤ CA * B * X ^ O' * t.Q ^ (-M) := by
    have : 0 ≤ B := by linarith
    positivity
  have hRO : (R : ℝ) ^ Of r ≤ (R : ℝ) ^ O := Real.rpow_le_rpow_of_exponent_le hR1 (hOr r hr'.2)
  have hRO2 : (R : ℝ) ^ O ≤ (CA * X ^ O') ^ O := Real.rpow_le_rpow (by linarith) hRle hO0
  have hsplit : (CA * X ^ O') ^ O = CA ^ O * X ^ (O' * O) := by
    rw [Real.mul_rpow hCA0.le hXO.le, ← Real.rpow_mul hX0.le]
  have hadd : X ^ (O' + O' * O) = X ^ O' * X ^ (O' * O) := Real.rpow_add hX0 _ _
  have hRpos : 0 ≤ (R : ℝ) ^ Of r := Real.rpow_nonneg (by linarith) _
  calc Cf r * (CA * B * X ^ O' * t.Q ^ (-M)) * (R : ℝ) ^ Of r
      ≤ |Cf r| * (CA * B * X ^ O' * t.Q ^ (-M)) * (R : ℝ) ^ Of r := by
        gcongr
        exact le_abs_self _
    _ ≤ Cs * (CA * B * X ^ O' * t.Q ^ (-M)) * (CA ^ O * X ^ (O' * O)) := by
        rw [← hsplit]
        gcongr
        · exact hCr r hr'.2
        · exact hRO.trans hRO2
    _ = Cs * CA * CA ^ O * B * X ^ (O' + O' * O) * t.Q ^ (-M) := by
        rw [hadd]; ring
theorem poincareL2NormBound_of (hT : SliceThetaMajorantBound) : PoincareL2NormBound := by
  intro U k _ _ r Z hr
  obtain ⟨K₀, O, h⟩ := hT U k r Z hr
  refine ⟨K₀, O, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := h K hK
  refine ⟨C, fun R c f hR hf hmP => ?_⟩
  have hpt : ∀ y, ‖f y‖ₑ ≤ (c.toNNReal : ENNReal) * ENNReal.ofReal (SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then 1 else 0)) := by
    intro y
    have h0 : 0 ≤ SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then (1 : ℝ) else 0) :=
      mul_nonneg (sliceArchWeight_nonneg₂ K y) (by split_ifs <;> norm_num)
    rw [← ofReal_norm, ← ENNReal.ofReal.eq_def c, ← ENNReal.ofReal_mul' h0]
    exact ENNReal.ofReal_le_ofReal (by have := hf y; rw [mul_assoc] at this; exact this)
  have hP : ∀ x, ‖Z.P f x‖ₑ ≤ (c.toNNReal : ENNReal) * ‖SliceThetaMajorant Z K R x‖ₑ := by
    intro x
    rw [enorm_eq_self]
    unfold Fix.P SliceThetaMajorant
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun u => ?_
    rw [enorm_mul]
    have hχ : ‖Z.χ u.1‖ₑ = 1 := by
      unfold Fix.χ
      rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]
    rw [hχ, mul_one, ← ENNReal.tsum_mul_left]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun a => hpt _)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' hmP (Filter.Eventually.of_forall hP) 2).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul]
  rcases le_or_gt 0 c with hc | hc
  · have : ((c.toNNReal : ENNReal)) = ENNReal.ofReal c := rfl
    rw [this]
    calc ENNReal.ofReal c * eLpNorm (SliceThetaMajorant Z K R) 2 (Z.μ.restrict Z.D)
        ≤ ENNReal.ofReal c * ENNReal.ofReal (C * (R : ℝ) ^ O) := by gcongr; exact hC R hR
      _ = ENNReal.ofReal (C * c * (R : ℝ) ^ O) := by
        rw [← ENNReal.ofReal_mul hc]; ring_nf
  · have : c.toNNReal = 0 := Real.toNNReal_of_nonpos hc.le
    rw [this]; simp

theorem sliceBoundedDenominatorSet_of_cpt {k : Fld} [NumberField k] {r : ℕ} {R : ℕ} {x a : RamanujanSelberg.G k r} (hx : ∀ w, cpt w x = cpt w a)
    (h : x ∈ SliceBoundedDenominatorSet R) : a ∈ SliceBoundedDenominatorSet R := by
  intro w i j
  have h1 := h w i j
  have e2 : cpt w x⁻¹ = cpt w a⁻¹ := by rw [map_inv, map_inv, hx w]
  rw [hx w, e2] at h1
  exact h1

theorem sliceDerivativeMajorant_of (hS : SliceSupportBound) (hD : SliceDecayBound) : SliceDerivativeMajorant := by
  intro k _ _ g n hBF K
  obtain ⟨O1, M1, h1⟩ := hS k g n hBF
  obtain ⟨O2, M2, h2⟩ := hD k g n hBF K
  refine ⟨|O1| + |O2|, max M1 M2, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ1, hk1⟩ := h1 M₀ (le_of_max_le_left hM₀)
  obtain ⟨κ2, hk2⟩ := h2 M₀ (le_of_max_le_right hM₀)
  refine ⟨max κ1 κ2, fun κ hκ l Φa hA M hM1 hM2 j hj => ?_⟩
  obtain ⟨C1, hC1⟩ := hk1 κ (le_of_max_le_left hκ) l Φa hA M hM1 hM2
  obtain ⟨C2, hC2⟩ := hk2 κ (le_of_max_le_right hκ) l Φa hA M hM1 hM2 j hj
  refine ⟨|C1| + |C2|, fun Φf B Lv y hB hinv hSz r hr t ht d hd => ?_⟩
  obtain ⟨R, hR0, hRle, hsupp⟩ := hC1 Φf B Lv y hB hinv hSz r hr t ht
  set X : ℝ := Lv * max 1 t.Q with hXdef
  have hLv : (1 : ℝ) ≤ Lv := by exact_mod_cast hSz.pos
  have hX1 : 1 ≤ X := by
    have := le_max_left (1 : ℝ) t.Q
    nlinarith
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 ≤ t.Q := by
    unfold ValuationSlice.Q
    exact Finset.prod_nonneg fun v _ => zpow_nonneg (by unfold RamanujanSelberg.q; positivity) _
  have hQM : 0 ≤ t.Q ^ (-M) := Real.rpow_nonneg hQ0 _
  have hE1 : X ^ O1 ≤ X ^ (|O1| + |O2|) :=
    Real.rpow_le_rpow_of_exponent_le hX1 ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hE2 : X ^ O2 ≤ X ^ (|O1| + |O2|) :=
    Real.rpow_le_rpow_of_exponent_le hX1 ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hXp1 : 0 ≤ X ^ O1 := Real.rpow_nonneg hX0.le _
  have hXp2 : 0 ≤ X ^ O2 := Real.rpow_nonneg hX0.le _
  have hB0 : 0 ≤ B := by linarith
  refine ⟨R, hR0, ?_, fun a => ?_⟩
  · calc (R : ℝ) ≤ C1 * X ^ O1 := hRle
      _ ≤ (|C1| + |C2|) * X ^ (|O1| + |O2|) := by
        gcongr
        exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · by_cases ha : a ∈ SliceBoundedDenominatorSet R
    · rw [if_pos ha, mul_one]
      have hW := sliceArchWeight_nonneg₂ (r := r) K a
      calc ‖der d (slice g _ r (Φa * Φf) M t) a‖ ≤ C2 * B * X ^ O2 * t.Q ^ (-M) * SliceArchWeight K a :=
            hC2 Φf B Lv y hB hinv hSz r hr t ht d hd a
        _ ≤ (|C1| + |C2|) * B * X ^ (|O1| + |O2|) * t.Q ^ (-M) * SliceArchWeight K a := by
          gcongr
          exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · rw [if_neg ha, mul_zero]
      have hz := ArtinGaloisProofs.SliceL2Bound.der_eq_zero d (slice g _ r (Φa * Φf) M t) a
        (fun x hx => by
          by_contra hne
          exact ha (sliceBoundedDenominatorSet_of_cpt hx (hsupp x hne))) a (fun _ => rfl)
      rw [hz, norm_zero]


def SliceFiniteIntegrality : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ O' C : ℝ, ∀ (Lv : ℕ), 0 < Lv → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, ∃ R : ℕ, 0 < R ∧
    (R : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
    ∀ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
      (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) →
      (∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ w i j, Valued.v ((Lv : w.adicCompletion k) *
        (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * ArtinGaloisProofs.SliceL2Bound.sliceIntegrandPoint g (2 * n + 1) r a b)).val i j) ≤ 1) →
      a ∈ SliceBoundedDenominatorSet R

def SliceFiniteIntegralityOfConj : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → SliceFiniteIntegrality

theorem sllSup_of (hA : SliceFiniteIntegralityOfConj) : SliceSupportBoundOfUnimodular := by
  intro U CS k _ _ g n hBF
  obtain ⟨O', C, hAl⟩ := hA CS k g n hBF
  refine ⟨O', 0, fun M₀ _ => ⟨0, fun κ _ l Φa hAr M _ _ => ⟨C, fun Φf B Lv y hB hinv hS r hr t ht => ?_⟩⟩⟩
  obtain ⟨R, hR0, hRle, hR⟩ := hAl Lv hS.pos r hr t
  refine ⟨R, hR0, hRle, fun a ha => ?_⟩
  obtain ⟨hcond, b, hb⟩ := ArtinGaloisProofs.SliceL2Bound.exists_of_slice g _ r _ M t a ha
  have hr' := Finset.mem_Icc.1 hr
  have hf : Φf (ArtinGaloisProofs.SliceL2Bound.sliceIntegrandPoint g (2 * n + 1) r a b) ≠ 0 := by
    intro h0; apply hb; rw [Pi.mul_apply, h0, mul_zero]
  have hc : ∀ x, g.c (g.c x) = x := (CS k g.c g.hc).1
  exact hR a b hcond (hS.supp _ (ArtinGaloisProofs.SliceL2Bound.sliceIntegrandPoint_mem_symmetricSpace g hc (by omega) a b) hf)


theorem sliceThetaMajorantBound_both (h1 : UnipotentStrongApproximation) (h2 : RationalPointWeightCount) (h3 : AdelicWeightL1Bound) : SliceThetaMajorantUniformBound ∧ SliceThetaMajorantBound := by
  constructor
  · intro U k _ _ r Z hr
    obtain ⟨B, hB⟩ := h1 k r
    obtain ⟨K2, O2, h2'⟩ := h2 k r hr
    refine ⟨max K2 0, O2, fun K hK => ?_⟩
    obtain ⟨C2, hC2⟩ := h2' K (le_of_max_le_left hK)
    have hK0 : 0 ≤ K := le_of_max_le_right hK
    set c : ℝ := (max B 1 ^ K) ^ Fintype.card (InfinitePlace k) with hcdef
    have hc : 0 ≤ c := pow_nonneg (Real.rpow_nonneg (by positivity) _) _
    refine ⟨c * |C2|, fun R hR => ?_⟩
    have hU : ∀ u : AdelicUpperUnipotent k r, ∃ γ : RationalGeneralLinear k r, (∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)) ≤ max B 1 ∧
        ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)⁻¹) ≤ max B 1) ∧ γ.1 * u.1 ∈ SliceBoundedDenominatorSet 1 := fun u => by
      obtain ⟨γ, hγ, hE⟩ := hB u
      exact ⟨γ, fun w => ⟨(hγ w).1.trans (le_max_left _ _), (hγ w).2.trans (le_max_left _ _)⟩, hE⟩
    calc ∫⁻ u in Z.DU, SliceThetaMajorant Z K R u.1 ∂Z.μU
        ≤ ∫⁻ u in Z.DU, ENNReal.ofReal c * ENNReal.ofReal (|C2| * (R : ℝ) ^ O2) ∂Z.μU := by
          refine lintegral_mono fun u => ?_
          refine (ArtinGaloisProofs.SliceL2Bound.sliceThetaMajorant_le hr Z K hK0 (max B 1) (le_max_right _ _) hU R u.1).trans ?_
          gcongr
          refine (hC2 R hR u.1).trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
          exact le_abs_self _
      _ = ENNReal.ofReal (c * |C2| * (R : ℝ) ^ O2) := by
          rw [setLIntegral_const, Z.one, mul_one, ← ENNReal.ofReal_mul hc, mul_assoc]
  · intro U k _ _ r Z hr
    obtain ⟨B, hB⟩ := h1 k r
    obtain ⟨K2, O2, h2'⟩ := h2 k r hr
    obtain ⟨K3, O3, h3'⟩ := h3 k r Z hr
    refine ⟨max (max K2 K3) 0, (O2 + O3) / 2, fun K hK => ?_⟩
    obtain ⟨C2, hC2⟩ := h2' K ((le_max_left _ _).trans ((le_max_left _ _).trans hK))
    obtain ⟨C3, hC3⟩ := h3' K ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
    have hK0 : 0 ≤ K := (le_max_right _ _).trans hK
    set c : ℝ := (max B 1 ^ K) ^ Fintype.card (InfinitePlace k) with hcdef
    have hc : 0 ≤ c := pow_nonneg (Real.rpow_nonneg (by positivity) _) _
    refine ⟨c * Real.sqrt (|C2| * |C3|), fun R hR => ?_⟩
    have hU : ∀ u : AdelicUpperUnipotent k r, ∃ γ : RationalGeneralLinear k r, (∀ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)) ≤ max B 1 ∧
        ArtinGalois.KA.entrywiseNorm (cI w (γ.1 * u.1)⁻¹) ≤ max B 1) ∧ γ.1 * u.1 ∈ SliceBoundedDenominatorSet 1 := fun u => by
      obtain ⟨γ, hγ, hE⟩ := hB u
      exact ⟨γ, fun w => ⟨(hγ w).1.trans (le_max_left _ _), (hγ w).2.trans (le_max_left _ _)⟩, hE⟩
    have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    set A2 : ℝ := |C2| * (R : ℝ) ^ O2 with hA2
    set A3 : ℝ := |C3| * (R : ℝ) ^ O3 with hA3
    have hA2n : 0 ≤ A2 := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hR1 _)
    have hA3n : 0 ≤ A3 := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hR1 _)
    have hTw : ∀ x, ArtinGaloisProofs.SliceL2Bound.AbsolutePoincareWeightSum K R x ≤ ENNReal.ofReal A2 := fun x =>
      (hC2 R hR x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hR1 _)))
    have hL : ∫⁻ y, ENNReal.ofReal (SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then 1 else 0)) ∂Z.μ ≤ ENNReal.ofReal A3 :=
      (hC3 R hR).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hR1 _)))
    have hunf := ArtinGaloisProofs.SliceL2Bound.unfold_le Z _ (ArtinGaloisProofs.SliceL2Bound.measurable_sliceArchWeight_mul_indicator hr K R) _ hTw
    have hpt : ∀ x, ‖SliceThetaMajorant Z K R x‖ₑ ≤ ‖ENNReal.ofReal c * ArtinGaloisProofs.SliceL2Bound.AbsolutePoincareWeightSum K R x‖ₑ := fun x => by
      rw [enorm_eq_self, enorm_eq_self]
      exact ArtinGaloisProofs.SliceL2Bound.sliceThetaMajorant_le hr Z K hK0 (max B 1) (le_max_right _ _) hU R x
    refine le_trans (le_of_eq (eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top ?_)) ?_
    · exact aestronglyMeasurable_lintegral_tsum (Z.μU.restrict Z.DU) (Z.μ.restrict Z.D) ⟨rfl⟩ ⟨rfl⟩ secondCountableTopology_adelicGL
        (ArtinGaloisProofs.SliceL2Bound.countable_rationalPoints₂ (k := k) (r := r))
        (by rw [Measure.restrict_apply_univ, Z.one]; exact ENNReal.one_lt_top) _
        (ArtinGaloisProofs.SliceL2Bound.measurable_sliceArchWeight_mul_indicator hr K R) (fun u => u.1) continuous_subtype_val (fun a => a.1)
    refine (ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) ENNReal.toReal_nonneg)
      (one_div_nonneg.2 ENNReal.toReal_nonneg)).trans ?_
    simp only [enorm_eq_self, ENNReal.toReal_ofNat]
    have hsq : ∫⁻ x, (ENNReal.ofReal c * ArtinGaloisProofs.SliceL2Bound.AbsolutePoincareWeightSum K R x) ^ (2 : ℝ) ∂(Z.μ.restrict Z.D) ≤
        ENNReal.ofReal ((c * Real.sqrt (|C2| * |C3|) * (R : ℝ) ^ ((O2 + O3) / 2)) ^ 2) := by
      calc ∫⁻ x, (ENNReal.ofReal c * ArtinGaloisProofs.SliceL2Bound.AbsolutePoincareWeightSum K R x) ^ (2 : ℝ) ∂(Z.μ.restrict Z.D)
          = ENNReal.ofReal c ^ 2 * ∫⁻ x in Z.D, (ArtinGaloisProofs.SliceL2Bound.AbsolutePoincareWeightSum K R x) ^ 2 ∂Z.μ := by
            rw [← lintegral_const_mul' _ _ (by finiteness)]
            refine lintegral_congr fun x => ?_
            rw [ENNReal.rpow_two, mul_pow]
        _ ≤ ENNReal.ofReal c ^ 2 * (ENNReal.ofReal A3 * ENNReal.ofReal A2) := by
            gcongr
            exact hunf.trans (by gcongr)
        _ = ENNReal.ofReal ((c * Real.sqrt (|C2| * |C3|) * (R : ℝ) ^ ((O2 + O3) / 2)) ^ 2) := by
            rw [← ENNReal.ofReal_mul hA3n, ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have e1 : ((R : ℝ) ^ ((O2 + O3) / 2)) ^ 2 = (R : ℝ) ^ O2 * (R : ℝ) ^ O3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hR1]
              by_cases h0 : (R : ℝ) = 0
              · have : (R : ℕ) = 0 := by exact_mod_cast h0
                omega
              · rw [← Real.rpow_add (lt_of_le_of_ne hR1 (Ne.symm h0))]; congr 1; push_cast; ring
            have e2 : Real.sqrt (|C2| * |C3|) ^ 2 = |C2| * |C3| := Real.sq_sqrt (by positivity)
            rw [mul_pow, mul_pow, e1, e2, hA2, hA3]; ring
    calc (∫⁻ x, (ENNReal.ofReal c * ArtinGaloisProofs.SliceL2Bound.AbsolutePoincareWeightSum K R x) ^ (2 : ℝ) ∂(Z.μ.restrict Z.D)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal ((c * Real.sqrt (|C2| * |C3|) * (R : ℝ) ^ ((O2 + O3) / 2)) ^ 2)) ^ (1 / (2 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal (c * Real.sqrt (|C2| * |C3|) * (R : ℝ) ^ ((O2 + O3) / 2)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by positivity)]

theorem sliceThetaMajorantBound_of (h1 : UnipotentStrongApproximation) (h2 : RationalPointWeightCount) (h3 : AdelicWeightL1Bound) : SliceThetaMajorantBound := (sliceThetaMajorantBound_both h1 h2 h3).2

def AdeleAdditiveStrongApproximation : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], ∃ B0 : ℝ, ∀ x : RamanujanSelberg.Ad k, ∃ q : k,
  (∀ w : InfinitePlace k, ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    ((x - algebraMap k (RamanujanSelberg.Ad k) q).1 w)‖ ≤ B0) ∧
  ∀ v : RamanujanSelberg.Pl k, Valued.v ((x - algebraMap k (RamanujanSelberg.Ad k) q).2 v) ≤ 1

theorem unipotentStrongApproximation_of (hA : AdeleAdditiveStrongApproximation) : UnipotentStrongApproximation := by
  intro k _ _ r
  obtain ⟨B0, h⟩ := hA k
  choose π hπ using h
  exact ArtinGaloisProofs.SliceL2Bound.unip_of_add B0 π (fun x => ⟨fun w => (hπ x).1 w, fun v => (hπ x).2 v⟩) r

theorem adeleAdditiveStrongApproximation_holds : AdeleAdditiveStrongApproximation := fun k _ _ => ArtinGaloisProofs.SliceL2Bound.add_approx k

theorem unipotentStrongApproximation_holds : UnipotentStrongApproximation := unipotentStrongApproximation_of adeleAdditiveStrongApproximation_holds

theorem rationalPointWeightCount_holds : RationalPointWeightCount := fun k _ _ r hr => ArtinGaloisProofs.SliceL2Bound.cnt_bound hr

theorem adelicWeightL1Bound_holds : AdelicWeightL1Bound := fun k _ _ r Z hr => ArtinGaloisProofs.SliceL2Bound.l1_bound hr Z

theorem j_of (h1 : UnipotentStrongApproximation) (h2 : RationalPointWeightCount) (h3 : AdelicWeightL1Bound) : J :=
  fun hS hD => sliceL2Bound_of_majorant (sliceDerivativeMajorant_of hS hD) (poincareL2NormBound_of (sliceThetaMajorantBound_of h1 h2 h3))
    ((ArtinGaloisProofs.SliceDerivativeRegularity.xDer3_of_K ArtinGalois.AutomorphicHeckeAnalysis.SD.slice_pointwise_bound_holds.1 ArtinGalois.AutomorphicHeckeAnalysis.SD.slice_pointwise_bound_holds.2
      (ArtinGalois.AutomorphicHeckeAnalysis.SD.slice_integrability_holds ArtinGalois.AutomorphicHeckeAnalysis.Wl.adelicFubiniClaim_holds).2).1 (sliceThetaMajorantBound_both h1 h2 h3).1 (sliceThetaMajorantBound_of h1 h2 h3)
      ArtinGalois.AutomorphicHeckeAnalysis.Th.xArchReg_holds hS hD)

theorem j2_of (h1 : UnipotentStrongApproximation) (h2 : RationalPointWeightCount) (h3 : AdelicWeightL1Bound) : J2 :=
  ⟨j_of h1 h2 h3, (sliceThetaMajorantBound_both h1 h2 h3).1, (sliceThetaMajorantBound_both h1 h2 h3).2⟩

theorem j2_of_add (hA : AdeleAdditiveStrongApproximation) (h2 : RationalPointWeightCount) (h3 : AdelicWeightL1Bound) : J2 := j2_of (unipotentStrongApproximation_of hA) h2 h3

theorem j2_of_cnt (h2 : RationalPointWeightCount) (h3 : AdelicWeightL1Bound) : J2 := j2_of unipotentStrongApproximation_holds h2 h3

theorem j2_of_l1 (h3 : AdelicWeightL1Bound) : J2 := j2_of unipotentStrongApproximation_holds rationalPointWeightCount_holds h3
end ArtinGaloisProofs.SliceL2Bound
