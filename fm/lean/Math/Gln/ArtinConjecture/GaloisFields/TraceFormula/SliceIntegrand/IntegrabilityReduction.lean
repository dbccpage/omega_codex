import Gln.ArtinConjecture.GaloisFields.Statements.Slices.KernelContinuity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SliceIntegrability
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SD

variable {k : Fld} [NumberField k] [IsCMField k]

def ArchimedeanDecayWeight (y : InfiniteAdeleRing k) : ℝ := ∏ w : InfinitePlace k, (1 + ‖y w‖) ^ (-3 : ℝ)

def HasDenominatorDividing (D : ℕ) (x : RamanujanSelberg.Ad k) : Prop := ∀ w : RamanujanSelberg.Pl k, Valued.v ((D : w.adicCompletion k) * x.2 w) ≤ 1

def ProductMajorant₂ (g : GlobalChoices k) (N r D : ℕ) (b : SliceIntegrationDomain g N r) : ℝ :=
  (∏ i, ArchimedeanDecayWeight (b.1 i).1.1 * (if HasDenominatorDividing D (b.1 i).1 then 1 else 0)) * ∏ i, ArchimedeanDecayWeight (b.2 i).1 * (if HasDenominatorDividing D (b.2 i) then 1 else 0)

def abI {r : ℕ} (a : RamanujanSelberg.G k r) : ℝ := ∏ w : InfinitePlace k, ‖(cI w a).det‖ ^ 2

def SliceAbsoluteValueFormula : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r),
  cnd t a → ab a = t.Q⁻¹ * abI a

def ArchimedeanMajorantBound : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∀ K : ℝ,
  ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ,
  ∀ r ∈ Finset.Icc 1 n, ∀ a : RamanujanSelberg.G k r, ∃ V ∈ 𝓝 a, (∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → eT a x s ∈ V) ∧
    ∀ a' ∈ V, ∀ b : SliceIntegrationDomain g (2 * n + 1) r,
      abI a' ^ ((((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M) * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ j *
        (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a' b)) ^ (-κ)) ≤
      C * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * ((∏ i, ArchimedeanDecayWeight (b.1 i).1.1) * ∏ i, ArchimedeanDecayWeight (b.2 i).1)

def FinitePlacesMajorantBound : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ O C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ (t : ValuationSlice k) (a : RamanujanSelberg.G k r),
      ∃ V ∈ 𝓝 a, (∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → eT a x s ∈ V) ∧ ∃ D : ℕ, 0 < D ∧
        (D : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O ∧
        ∀ a' ∈ V, ∀ b : SliceIntegrationDomain g (2 * n + 1) r, cnd t a' → Φf (sP g (2 * n + 1) r a' b) ≠ 0 →
          ‖Φf (sP g (2 * n + 1) r a' b)‖ ≤ B ∧ t.Q⁻¹ ≤ C * (Lv * max 1 t.Q) ^ O ∧
          (∀ i, HasDenominatorDividing D (b.1 i).1) ∧ ∀ i, HasDenominatorDividing D (b.2 i)

def ProductMajorantIntegrable₃ : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ),
  ∃ C E : ℝ, ∀ r ∈ Finset.Icc 1 n, ∀ D : ℕ, 0 < D →
    Integrable (ProductMajorant₂ g (2 * n + 1) r D) (meas g (2 * n + 1) r) ∧
    ∫ b, ProductMajorant₂ g (2 * n + 1) r D b ∂(meas g (2 * n + 1) r) ≤ C * (D : ℝ) ^ E

lemma q_pos (w : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero (by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)

lemma Q_pos (t : ValuationSlice k) : 0 < t.Q := by
  unfold ValuationSlice.Q Finsupp.prod
  exact Finset.prod_pos fun v _ => zpow_pos (q_pos v.1) _

lemma wt_nonneg (y : InfiniteAdeleRing k) : 0 ≤ ArchimedeanDecayWeight y :=
  Finset.prod_nonneg fun w _ => Real.rpow_nonneg (by positivity) _

lemma denominatorWeight_nonneg (g : GlobalChoices k) (N r D : ℕ) (b : SliceIntegrationDomain g N r) : 0 ≤ ProductMajorant₂ g N r D b := by
  unfold ProductMajorant₂
  apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro i _ <;> apply mul_nonneg (wt_nonneg _) <;>
    split_ifs <;> norm_num

lemma denominatorWeight_eq_prod (g : GlobalChoices k) (N r D : ℕ) (b : SliceIntegrationDomain g N r) (h1 : ∀ i, HasDenominatorDividing D (b.1 i).1) (h2 : ∀ i, HasDenominatorDividing D (b.2 i)) :
    ProductMajorant₂ g N r D b = (∏ i, ArchimedeanDecayWeight (b.1 i).1.1) * ∏ i, ArchimedeanDecayWeight (b.2 i).1 := by
  unfold ProductMajorant₂
  simp [h1, h2]

lemma mnorm_nonneg {N : ℕ} (m : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm m := by
  unfold ArtinGalois.KA.entrywiseNorm
  positivity

lemma sliceArchWeight_nonneg {r : ℕ} (K : ℝ) (a : RamanujanSelberg.G k r) : 0 ≤ ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight
  exact Finset.prod_nonneg fun w _ => Real.rpow_nonneg (add_nonneg (mnorm_nonneg _) (mnorm_nonneg _)) _

lemma archimedeanAbs_nonneg {r : ℕ} (a : RamanujanSelberg.G k r) : 0 ≤ abI a :=
  Finset.prod_nonneg fun w _ => by positivity

lemma core (hA : SliceAbsoluteValueFormula) (g : GlobalChoices k) (n r : ℕ) (hr : r ≤ n) (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ) (Lv : ℕ)
    (M κ : ℝ) (j : ℕ) (t : ValuationSlice k) (K : ℝ) (a : RamanujanSelberg.G k r) (V : Set (RamanujanSelberg.G k r)) (C1 C2 O C3 E : ℝ) (D : ℕ)
    (hB : 1 ≤ B) (hLv : 0 < Lv) (hD : 0 < D) (hDle : (D : ℝ) ≤ C2 * (Lv * max 1 t.Q) ^ O)
    (h1 : ∀ a' ∈ V, ∀ b : SliceIntegrationDomain g (2 * n + 1) r,
      abI a' ^ ((((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M) * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ j *
        (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a' b)) ^ (-κ)) ≤
      C1 * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * ((∏ i, ArchimedeanDecayWeight (b.1 i).1.1) * ∏ i, ArchimedeanDecayWeight (b.2 i).1))
    (h2 : ∀ a' ∈ V, ∀ b : SliceIntegrationDomain g (2 * n + 1) r, cnd t a' → Φf (sP g (2 * n + 1) r a' b) ≠ 0 →
          ‖Φf (sP g (2 * n + 1) r a' b)‖ ≤ B ∧ t.Q⁻¹ ≤ C2 * (Lv * max 1 t.Q) ^ O ∧
          (∀ i, HasDenominatorDividing D (b.1 i).1) ∧ ∀ i, HasDenominatorDividing D (b.2 i))
    (h3 : Integrable (ProductMajorant₂ g (2 * n + 1) r D) (meas g (2 * n + 1) r) ∧
      ∫ b, ProductMajorant₂ g (2 * n + 1) r D b ∂(meas g (2 * n + 1) r) ≤ C3 * (D : ℝ) ^ E) :
    ∃ Bd : SliceIntegrationDomain g (2 * n + 1) r → ℝ, Integrable Bd (meas g (2 * n + 1) r) ∧
      (∀ a' ∈ V, ∀ b, IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ j t a' b ≤ Bd b) ∧
      ∫ b, Bd b ∂(meas g (2 * n + 1) r) ≤ (max C1 0 * max C3 0 * (max 1 C2) ^ ((n : ℝ) + max E 0)) * B *
        (Lv * max 1 t.Q) ^ (max O 0 * ((n : ℝ) + max E 0)) * t.Q ^ (-M) * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a := by
  have hQ : 0 < t.Q := Q_pos t
  have hX1 : (1 : ℝ) ≤ Lv * max 1 t.Q := by
    have : (1 : ℝ) ≤ Lv := by exact_mod_cast hLv
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Lv * max 1 t.Q := mul_le_mul this (le_max_left _ _) zero_le_one (by linarith)
  set X : ℝ := Lv * max 1 t.Q with hX
  set P : ℝ := max 1 (C2 * X ^ O) with hP
  have hP1 : 1 ≤ P := le_max_left _ _
  have hP0 : 0 < P := by linarith
  have hS0 := sliceArchWeight_nonneg (k := k) K a
  have hC10 : 0 ≤ max C1 0 := le_max_right _ _
  have hQM : 0 ≤ t.Q ^ (-M) := Real.rpow_nonneg hQ.le _
  have hPn : 0 ≤ P ^ (n : ℝ) := Real.rpow_nonneg hP0.le _
  set K0 : ℝ := t.Q ^ (-M) * P ^ (n : ℝ) * max C1 0 * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * B with hK0d
  have hK0 : 0 ≤ K0 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hQM hPn) hC10) hS0) (by linarith : (0 : ℝ) ≤ B)
    simpa [hK0d] using this
  refine ⟨fun b => K0 * ProductMajorant₂ g (2 * n + 1) r D b, h3.1.const_mul K0, ?_, ?_⟩
  · intro a' ha' b
    show _ ≤ K0 * ProductMajorant₂ g (2 * n + 1) r D b
    have hF0 := denominatorWeight_nonneg g (2 * n + 1) r D b
    unfold IntegrandDerivativeMajorant
    by_cases hc : cnd t a'
    · by_cases hz : Φf (sP g (2 * n + 1) r a' b) = 0
      · simp only [hz, norm_zero, mul_zero]
        exact mul_nonneg hK0 hF0
      · obtain ⟨hb, hq, hx1, hx2⟩ := h2 a' ha' b hc hz
        rw [if_pos hc, hA k r t a' hc, denominatorWeight_eq_prod _ _ _ _ b hx1 hx2]
        set d : ℝ := (((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 with hd
        have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
        have hd0 : 0 ≤ d := by rw [hd]; push_cast; linarith
        have hdn : d ≤ n := by rw [hd]; push_cast; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
        have hqd : t.Q⁻¹ ^ d ≤ P ^ (n : ℝ) :=
          (Real.rpow_le_rpow (inv_nonneg.2 hQ.le) (hq.trans (le_max_right _ _)) hd0).trans
            (Real.rpow_le_rpow_of_exponent_le hP1 hdn)
        have hsplit : t.Q⁻¹ ^ (d + M) = t.Q ^ (-M) * t.Q⁻¹ ^ d := by
          rw [Real.rpow_add (inv_pos.2 hQ), Real.inv_rpow hQ.le M, Real.rpow_neg hQ.le]; ring
        set W0 : ℝ := (∏ i, ArchimedeanDecayWeight (b.1 i).1.1) * ∏ i, ArchimedeanDecayWeight (b.2 i).1 with hW0
        have hW : 0 ≤ W0 := by rw [hW0, ← denominatorWeight_eq_prod _ _ _ _ b hx1 hx2]; exact hF0
        set A : ℝ := abI a' ^ (d + M) * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ j *
          (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a' b)) ^ (-κ)) with hAd
        have hA1 : A ≤ max C1 0 * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * W0 :=
          (h1 a' ha' b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0) hW)
        have hA0 : 0 ≤ A := by
          rw [hAd]
          refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (archimedeanAbs_nonneg _) _) (pow_nonneg ?_ _))
            (Finset.prod_nonneg fun w _ => Real.rpow_nonneg (mnorm_nonneg _) _)
          have : 0 ≤ ArchimedeanRowSize g (2 * n + 1) r b := by
            unfold ArchimedeanRowSize
            refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => ?_
            split_ifs <;> positivity
          linarith
        rw [Real.mul_rpow (inv_nonneg.2 hQ.le) (archimedeanAbs_nonneg a')]
        have heq : t.Q⁻¹ ^ (d + M) * abI a' ^ (d + M) * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ j *
            (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a' b)) ^ (-κ)) *
            ‖Φf (sP g (2 * n + 1) r a' b)‖ = (t.Q ^ (-M) * t.Q⁻¹ ^ d) * A * ‖Φf (sP g (2 * n + 1) r a' b)‖ := by
          rw [hsplit, hAd]; ring
        rw [heq]
        calc (t.Q ^ (-M) * t.Q⁻¹ ^ d) * A * ‖Φf (sP g (2 * n + 1) r a' b)‖
            ≤ (t.Q ^ (-M) * P ^ (n : ℝ)) * (max C1 0 * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * W0) * B := by
              apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqd hQM) hA1 hA0 (mul_nonneg hQM hPn)) hb
                (norm_nonneg _) (mul_nonneg (mul_nonneg hQM hPn) (mul_nonneg (mul_nonneg hC10 hS0) hW))
          _ = K0 * W0 := by rw [hK0d]; ring
    · rw [if_neg hc]
      simp only [zero_mul]
      exact mul_nonneg hK0 hF0
  · show ∫ b, K0 * ProductMajorant₂ g (2 * n + 1) r D b ∂(meas g (2 * n + 1) r) ≤ _
    rw [integral_const_mul]
    have hE0 : 0 ≤ max E 0 := le_max_right _ _
    have hC30 : 0 ≤ max C3 0 := le_max_right _ _
    have hC21 : 1 ≤ max 1 C2 := le_max_left _ _
    have hB0 : 0 ≤ B := by linarith
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hDP : (D : ℝ) ≤ P := hDle.trans (le_max_right _ _)
    have hI : ∫ b, ProductMajorant₂ g (2 * n + 1) r D b ∂(meas g (2 * n + 1) r) ≤ max C3 0 * P ^ max E 0 :=
      h3.2.trans (mul_le_mul (le_max_left _ _)
        ((Real.rpow_le_rpow_of_exponent_le hD1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) hDP hE0)) (Real.rpow_nonneg (by linarith) _) hC30)
    have hPX : P ≤ max 1 C2 * X ^ max O 0 :=
      max_le (one_le_mul_of_one_le_of_one_le hC21 (Real.one_le_rpow hX1 (le_max_right _ _)))
        (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _))
          (Real.rpow_nonneg (by linarith) _) (by linarith))
    have hnE : (0 : ℝ) ≤ (n : ℝ) + max E 0 := by positivity
    have hPow : P ^ ((n : ℝ) + max E 0) ≤ max 1 C2 ^ ((n : ℝ) + max E 0) * X ^ (max O 0 * ((n : ℝ) + max E 0)) := by
      rw [Real.rpow_mul (by linarith), ← Real.mul_rpow (by linarith) (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow hP0.le hPX hnE
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hQM) hC10) hS0) hB0) hC30
    calc K0 * ∫ b, ProductMajorant₂ g (2 * n + 1) r D b ∂(meas g (2 * n + 1) r)
        ≤ K0 * (max C3 0 * P ^ max E 0) := mul_le_mul_of_nonneg_left hI hK0
      _ = t.Q ^ (-M) * (P ^ (n : ℝ) * P ^ max E 0) * max C1 0 * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * B * max C3 0 := by
          rw [hK0d]; ring
      _ = t.Q ^ (-M) * P ^ ((n : ℝ) + max E 0) * max C1 0 * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * B * max C3 0 := by
          rw [← Real.rpow_add hP0]
      _ ≤ t.Q ^ (-M) * (max 1 C2 ^ ((n : ℝ) + max E 0) * X ^ (max O 0 * ((n : ℝ) + max E 0))) * max C1 0 *
            ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * B * max C3 0 := hstep
      _ = _ := by ring

theorem slice_integrable_of_factors (hA : SliceAbsoluteValueFormula) (hR : ArchimedeanMajorantBound) (hF : FinitePlacesMajorantBound) (hV : ProductMajorantIntegrable₃) : ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → MajorantIntegralBound := by
  intro hAd hAR hU hCS k _ _ g n hBF K
  obtain ⟨O, C2, hF'⟩ := hF hAR hU hCS k g n hBF
  obtain ⟨C3, E, hV'⟩ := hV hAd hCS k g n
  obtain ⟨M₁, hR'⟩ := hR hAR hU hCS k g n hBF K
  refine ⟨max O 0 * ((n : ℝ) + max E 0), M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hR' M₀ hM₀
  refine ⟨κ₀, fun κ hκ' M h1 h2 j hj => ?_⟩
  obtain ⟨C1, hC1⟩ := hκ κ hκ' M h1 h2 j hj
  refine ⟨max C1 0 * max C3 0 * (max 1 C2) ^ ((n : ℝ) + max E 0),
    fun Φf B Lv y hB hfin hS r hr t a => ?_⟩
  obtain ⟨V1, -, hT1, hb1⟩ := hC1 r hr a
  obtain ⟨V2, -, hT2, D, hD0, hDle, hb2⟩ := hF' Φf B Lv y hB hfin hS r hr t a
  obtain ⟨Bd, hI, hle, hint⟩ := core hA g n r (Finset.mem_Icc.1 hr).2 Φf B Lv M κ j t K a (V1 ∩ V2) C1 C2 O C3 E D
    hB hS.pos hD0 hDle (fun a' ha' b => hb1 a' ha'.1 b) (fun a' ha' b => hb2 a' ha'.2 b) (hV' r hr D hD0)
  exact ⟨Bd, hI, fun x s hs b => hle _ ⟨hT1 x s hs, hT2 x s hs⟩ b, hint⟩

theorem sliceIntegrand_integrable_of_adelicFubini (hA : SliceAbsoluteValueFormula) (hR : ArchimedeanMajorantBound) (hF : FinitePlacesMajorantBound) (hV : ProductMajorantIntegrable₃) : ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → NeighbourhoodMajorantIntegral := by
  intro hAd hAR hU hCS k _ _ g n hBF
  obtain ⟨O, C2, hF'⟩ := hF hAR hU hCS k g n hBF
  obtain ⟨C3, E, hV'⟩ := hV hAd hCS k g n
  obtain ⟨M₁, hR'⟩ := hR hAR hU hCS k g n hBF 0
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hR' M₀ hM₀
  refine ⟨κ₀, fun κ hκ' M h1 h2 j hj Φf B Lv y hB hfin hS r hr t a => ?_⟩
  obtain ⟨C1, hC1⟩ := hκ κ hκ' M h1 h2 j hj
  obtain ⟨V1, hV1, -, hb1⟩ := hC1 r hr a
  obtain ⟨V2, hV2, -, D, hD0, hDle, hb2⟩ := hF' Φf B Lv y hB hfin hS r hr t a
  obtain ⟨Bd, hI, hle, -⟩ := core hA g n r (Finset.mem_Icc.1 hr).2 Φf B Lv M κ j t 0 a (V1 ∩ V2) C1 C2 O C3 E D
    hB hS.pos hD0 hDle (fun a' ha' b => hb1 a' ha'.1 b) (fun a' ha' b => hb2 a' ha'.2 b) (hV' r hr D hD0)
  exact ⟨V1 ∩ V2, Filter.inter_mem hV1 hV2, Bd, hI, hle⟩

theorem slice_integrability_of_factors (hA : SliceAbsoluteValueFormula) (hR : ArchimedeanMajorantBound) (hF : FinitePlacesMajorantBound) (hV : ProductMajorantIntegrable₃) : ArtinGalois.AutomorphicHeckeAnalysis.SD.MajorantIntegralsOfFubini :=
  fun hAd => ⟨slice_integrable_of_factors hA hR hF hV hAd, sliceIntegrand_integrable_of_adelicFubini hA hR hF hV hAd⟩

end ArtinGalois.AutomorphicHeckeAnalysis.SliceIntegrability
