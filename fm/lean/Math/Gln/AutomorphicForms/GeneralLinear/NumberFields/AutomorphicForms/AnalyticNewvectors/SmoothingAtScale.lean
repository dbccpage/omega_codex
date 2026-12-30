import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.KirillovConstruction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SobolevNormsOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Best
open DerivativeWords Fam KirillovConstruction
open SmoothVectorOrbitMap (Bump)

def tau (t : EE k) (y : ArchimedeanMatrix₂ k (m + 1)) : ArchimedeanMatrix₂ k (m + 1) := 1 + dl t * y
def IsBumpAtAllScales (B : ArchimedeanMatrix₂ k (m + 1) → ℂ) : Prop := ∀ t, ‖t‖ ≤ 1 → Bump B (tau t)
theorem tau_d (t : EE k) (y : ArchimedeanMatrix₂ k (m + 1)) : HasFDerivAt (tau t) (ContinuousLinearMap.mul ℝ _ (dl t)) y :=
  (ContinuousLinearMap.mul ℝ _ (dl t)).hasFDerivAt.const_add 1
variable (k m) in
def bz := (bs k m).prod (bs k m)
variable (k m) in
abbrev SmoothingIndex := (Fin (Module.finrank ℝ (ArchimedeanMatrix₂ k (m + 1))) ⊕ Fin (Module.finrank ℝ (ArchimedeanMatrix₂ k (m + 1)))) × Fin (Module.finrank ℝ (ArchimedeanMatrix₂ k (m + 1)))
def cw (a b c : ArchimedeanMatrix₂ k (m + 1)) (p : SmoothingIndex k m) : ℝ := (bs k m).coord p.2 (((bz k m p.1).1 + a * (bz k m p.1).2 * b) * c)
theorem expand (a b c X X' : ArchimedeanMatrix₂ k (m + 1)) : (X + a * X' * b) * c = ∑ p, ((bz k m).coord p.1 (X, X') * cw a b c p) • bs k m p.2 := by
  have e := (bz k m).sum_repr (X, X')
  simp only [Fintype.sum_prod_type, mul_smul, ← Finset.smul_sum, cw, Module.Basis.coord_apply, Module.Basis.sum_repr]
  generalize (bz k m).repr (X, X') = z at e ⊢
  rw [← show _ = X from congrArg Prod.fst e, ← show _ = X' from congrArg Prod.snd e]
  simp only [Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Prod.smul_fst, Prod.smul_snd, mul_smul_comm,
    smul_mul_assoc, ← smul_add]
theorem contDiffAt_cutoffWeight {a b c : ArchimedeanMatrix₂ k (m + 1) → ArchimedeanMatrix₂ k (m + 1)} {x} {r : ℕ} (ha : ContDiffAt ℝ r a x) (hb : ContDiffAt ℝ r b x) (hc : ContDiffAt ℝ r c x) (p) :
    ContDiffAt ℝ r (fun y => (cw (a y) (b y) (c y) p : ℂ)) x := ofRealCLM.contDiff.contDiffAt.comp x (((lin ((bs k m).coord p.2)).1 r).contDiffAt.comp x
  ((contDiffAt_const.add ((ha.mul contDiffAt_const).mul hb)).mul hc))
variable (k m) in
theorem co_le : ∃ K : SmoothingIndex k m → ℝ, ∀ p, 0 ≤ K p ∧ ∀ X X', ‖X'‖ ≤ ‖X‖ → ‖((bz k m).coord p.1 (X, X') : ℂ)‖ ≤ K p * ‖X‖ := by
  have := Module.Finite.of_basis (bz k m)
  choose K K0 hK using fun p : SmoothingIndex k m => (lin ((bz k m).coord p.1)).2
  exact ⟨K, fun p => ⟨K0 p, fun X X' h => by simpa only [norm_real, Prod.norm_mk, max_eq_left h] using hK p (X, X')⟩⟩

theorem int_sum {Y ι : Type} [MeasurableSpace Y] [Fintype ι] {μ : Measure Y} (c : ι → ℂ) {F : ι → Y → AdelicBoundedContinuous k n} (hF : ∀ i, Integrable (F i) μ) {f : Y → AdelicBoundedContinuous k n}
    (h : ∀ y, f y = ∑ i, c i • F i y) : ∫ y, f y ∂μ = ∑ i, c i • ∫ y, F i y ∂μ := by
  simp only [h, ← integral_smul]
  exact integral_finsetSum _ fun i _ => (hF i).smul (c i)
theorem parts' {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] (μ : Measure Y) [FiniteDimensional ℝ Y] [BorelSpace Y]
    [μ.IsAddHaarMeasure] {b : Y → ℂ} {τ : Y → ArchimedeanMatrix₂ k n} {w : AdelicBoundedContinuous k n} (h : Bump b τ) (s : IsSmoothVector₃ w) (e : Y) {Z} (hZ : ∀ x, fderiv ℝ τ x e = Z) :
    Integrable (fun x => b x • fderiv ℝ (orb w) (τ x) Z) μ ∧ ∫ x, b x • fderiv ℝ (orb w) (τ x) Z ∂μ = -fam μ (fun x => fderiv ℝ b x e) τ w := by
  simpa only [hZ] using parts μ h s e
abbrev IsBorelNormedSpace (Y : Type) [NormedAddCommGroup Y] [MeasurableSpace Y] : Prop := BorelSpace Y
abbrev IsAdditiveHaar {Y : Type} [NormedAddCommGroup Y] [MeasurableSpace Y] (μ : Measure Y) : Prop := μ.IsAddHaarMeasure
variable [MeasurableSpace (ArchimedeanMatrix₂ k (m + 1))] [IsBorelNormedSpace (ArchimedeanMatrix₂ k (m + 1))] (μ : Measure (ArchimedeanMatrix₂ k (m + 1))) [IsAdditiveHaar μ] [AdeleTopologyProperties k] (H : St_lie k)
include H
theorem smoothing_norm_bound (r : ℕ) : ∀ B, IsBumpAtAllScales B → ∃ C, 0 ≤ C ∧ ∀ t φ, ‖t‖ ≤ 1 → IsSmoothVector₃ φ → IsSobolevNormLe r t (C * ‖φ‖) (fam μ B (tau t) φ) := by
  have z : ∀ B, IsBumpAtAllScales B → ∀ t φ, ‖t‖ ≤ 1 → ‖fam μ B (tau t) φ‖ ≤ (∫ x, ‖B x‖ ∂μ) * ‖φ‖ := fun B h t φ ht => int_le μ (h t ht) fun _ _ => orb_le _ _
  have z0 : ∀ B : ArchimedeanMatrix₂ k (m + 1) → ℂ, 0 ≤ ∫ x, ‖B x‖ ∂μ := fun B => integral_nonneg fun _ => norm_nonneg _
  induction r with
  | zero => exact fun B h => ⟨_, z0 B, fun t φ ht _ => wordNormBound_zero_of_norm_le (z B h t φ ht)⟩
  | succ r ih =>
    intro B h
    obtain ⟨K, hK⟩ := co_le k m
    have b1 : ∀ p, IsBumpAtAllScales fun y => cw 1 y 1 p * B y := fun p t ht => bump_mul (h t ht) fun _ _ _ => contDiffAt_cutoffWeight contDiffAt_const contDiffAt_id contDiffAt_const p
    choose C C0 hC using fun p => ih _ fun t ht => bump_d (b1 p t ht) (bs k m p.2)
    have s0 : 0 ≤ ∑ p, K p * C p := Finset.sum_nonneg fun p _ => mul_nonneg (hK p).1 (C0 p)
    refine ⟨∫ x, ‖B x‖ ∂μ + ∑ p, K p * C p, add_nonneg (z0 B) s0, fun t φ ht s => wordNormBound_succ ((z B h t φ ht).trans (by gcongr; linarith)) fun X hX => ?_⟩
    have e : der (dl t * X) (fam μ B (tau t) φ) = ∑ p, (-((bz k m).coord p.1 (X, X * dl t) : ℂ)) •
        fam μ (fun x => fderiv ℝ (fun y => cw 1 y 1 p * B y) x (bs k m p.2)) (tau t) φ := by
      have P := fun p => parts' μ (b1 p t ht) s (bs k m p.2) (Z := dl t * bs k m p.2) fun x => DFunLike.congr_fun (tau_d t x).fderiv _
      refine ((sm μ H (h t ht) s).2 [_]).trans ((int_sum (fun p => ((bz k m).coord p.1 (X, X * dl t) : ℂ)) (fun p => (P p).1)
        fun y => ?_).trans (Finset.sum_congr rfl fun p _ => by rw [(P p).2, smul_neg, neg_smul]; rfl))
      by_cases c : B y = 0
      · simp [c]
      obtain ⟨g, eg⟩ := ((h t ht).2.2 y (subset_tsupport _ c)).1
      have := expand 1 y 1 X (X * dl t)
      rw [mul_one, one_mul, mul_assoc, ← mul_one_add, ← tau, ← eg] at this
      show B y • der _ (orb φ (tau t y)) = _
      rw [← eg, orb_unit, (H.rt _ φ g _ s).1, mul_assoc, ← (H.rt _ φ g _ s).2, mul_assoc, this]
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finset.smul_sum, ← coe_smul, smul_smul]
      exact Finset.sum_congr rfl fun p _ => by congr 1; push_cast; ring
    rw [e]
    have s1 := fun p => (sm μ H (bump_d (b1 p t ht) (bs k m p.2)) s).1
    refine wordNormBound_mono (wordNormBound_sum H _ (fun p => smoothVector_smul₃ H (s1 p) _) fun p => wordNormBound_smul H (s1 p) (hC p t φ ht s) _) le_rfl ?_
    rw [add_mul, Finset.sum_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg (z0 B) (norm_nonneg _)) (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_right (((hK p).2 _ _ (DerivativeNormBounds.mul_le le_rfl (DerivativeNormBounds.norm_lastDiag_le ht le_rfl))).trans (mul_le_of_le_one_right (hK p).1 hX))
      (mul_nonneg (C0 p) (norm_nonneg _))

theorem flat (b : ℕ) {B} (h : IsBumpAtAllScales B) : ∃ C, 0 ≤ C ∧ ∀ V t (R : ℝ) (Λ : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ), Spc V → ‖t‖ ≤ 1 → 0 ≤ R →
    (∀ ψ ∈ V, ∀ X A, IsSmoothVector₃ ψ → ‖X‖ ≤ 1 → IsSobolevNormLe b 0 A ψ → ‖Λ (der (dl t * X) ψ)‖ ≤ R * A) → ∀ φ ∈ V, ∀ X, IsSmoothVector₃ φ →
      ‖Λ (fam μ B (tau 0) (der (dl t * X) φ))‖ ≤ C * R * ‖φ‖ * ‖X‖ := by
  have h0 := h 0 (by simp)
  obtain ⟨K, hK⟩ := co_le k m
  have b1 : ∀ p, IsBumpAtAllScales fun y => cw (dl 0 * y) 1 (Ring.inverse (tau 0 y)) p * B y := fun p t ht => bump_mul (h t ht) fun _ hx r =>
    contDiffAt_cutoffWeight (contDiffAt_const.mul contDiffAt_id) contDiffAt_const (bump_inv h0 hx r) p
  have b0 := fun p => b1 p 0 (by simp)
  choose C C0 hC using fun p => smoothing_norm_bound μ H b _ (b1 p)
  refine ⟨∑ p, K p * ‖bs k m p.2‖ * C p, Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hK p).1 (norm_nonneg _)) (C0 p),
    fun V t R Λ hV ht R0 hR φ hφ X s => ?_⟩
  have e : fam μ B (tau 0) (der (dl t * X) φ) = ∑ p, ((bz k m).coord p.1 (X, dl t * X) : ℂ) •
      wd [dl t * bs k m p.2] (fam μ (fun y => cw (dl 0 * y) 1 (Ring.inverse (tau 0 y)) p * B y) (tau 0) φ) := by
    simp only [(sm μ H (b0 _) s).2]
    refine int_sum _ (fun p => integrable_bump_smul_wd_orb μ H (b0 p) s _) fun y => ?_
    by_cases c : B y = 0
    · simp [c]
    obtain ⟨g, eg⟩ := (h0.2.2 y (subset_tsupport _ c)).1
    have e1 : dl t * X = g.inv * (dl t * ((X + dl 0 * y * (dl t * X) * 1) * g.inv)) * g.val := by
      rw [mul_assoc, mul_assoc, mul_assoc, g.inv_val, mul_one, mul_one, mul_add (dl t), ← mul_assoc (dl t), ← mul_assoc (dl t), lastDiag_mul_zero,
        ← one_add_mul, ← tau, ← eg, ← mul_assoc, ← mul_assoc, g.inv_val, one_mul]
    simp only [Pi.smul_apply, ← eg, orb_unit, Ring.inverse_unit, wd, List.foldr]
    conv_lhs => rw [e1, ← (H.rt _ φ g _ s).1, expand]
    simp only [Finset.mul_sum, mul_smul_comm, der_sum, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun p _ => by congr 1; rw [Units.inv_eq_val_inv]; push_cast; ring
  rw [e, map_sum]
  simp only [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun p _ => ?_
  have n0 := norm_pos_iff.2 ((bs k m).ne_zero p.2)
  have := hR _ (mem μ hV hφ) (‖bs k m p.2‖⁻¹ • bs k m p.2) _ (sm μ H (b0 p) s).1 (by simp [norm_smul, n0.ne']) (hC p 0 φ (by simp) s)
  rw [mul_smul_comm, der_smul, map_smul, norm_smul, norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ n0] at this
  rw [map_smul, norm_smul]
  exact (mul_le_mul ((hK p).2 _ _ ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (DerivativeNormBounds.norm_lastDiag_le ht le_rfl)))) this (norm_nonneg _)
    (mul_nonneg (hK p).1 (norm_nonneg _))).trans_eq (by ring)
end Best

end GeneralLinearForms.Growth
