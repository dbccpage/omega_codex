import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SmoothMeansOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace KirillovConstruction
open DerivativeWords Fam
open SmoothVectorOrbitMap (Bump)
open scoped RealInnerProductSpace

theorem lastDiag_mul_zero (t : EE k) : (dl t * dl 0 : ArchimedeanMatrix₂ k (m + 1)) = dl 0 := by
  simp only [dl, diagonal_mul_diagonal]; congr 1; ext1 i; split_ifs <;> simp
theorem lastDiag_one : (dl 1 : ArchimedeanMatrix₂ k (m + 1)) = 1 := by simp [dl]
theorem mirabolic_of_lastDiag_zero_mul {g : GL (Fin (m + 1)) (EE k)} (h : dl 0 * (g.val - 1) = g.val - 1) : IsUnipotentFromRow m g := fun a b c _ => by
  obtain rfl : a = Fin.last m := Fin.ext (by have := a.2; simp; omega)
  have := congrFun (congrFun h (Fin.last m)) b
  simp only [dl, diagonal_mul, ite_true, zero_mul, Matrix.sub_apply] at this
  rw [← one_apply]; exact sub_eq_zero.1 this.symm
theorem inv_P {g : GL (Fin (m + 1)) (EE k)} (h : dl 0 * (g.val - 1) = g.val - 1) {D} (hD : dl 0 * D = D) : dl 0 * (g.inv * D) = g.inv * D := by
  have e : g.inv = 1 - (g.val - 1) * g.inv := by rw [sub_mul, g.val_inv]; simp
  rw [e, sub_mul, mul_sub, one_mul, hD, ← mul_assoc, ← mul_assoc, h]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {b : X → ℂ} {τ : X → ArchimedeanMatrix₂ k (m + 1)} {w : AdelicBoundedContinuous k (m + 1)}
def lu (u : X) : X →L[ℝ] ℂ := (innerSL ℝ u).smulRight (-2 * Real.pi * I)
def eb (u : X) (b : X → ℂ) (x : X) : ℂ := exp (lu u x) * b x
theorem bump_eb {n} {τ : X → ArchimedeanMatrix₂ k n} (h : Bump b τ) (u) : Bump (eb u b) τ := bump_mul h fun _ _ _ => (lu u).contDiff.contDiffAt.cexp
theorem norm_eb (u x) : ‖eb u b x‖ = ‖b x‖ := by simp [eb, lu, norm_exp]
theorem fderiv_eb (h : Bump b τ) (u e x) : fderiv ℝ (eb u b) x e = lu u e * eb u b x + eb u (fun x => fderiv ℝ b x e) x := by
  rw [show fderiv ℝ (eb u b) x = _ from ((lu u).hasFDerivAt.cexp.mul (h.1.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [eb]; ring
variable (k m) in
def bs := Module.finBasis ℝ (ArchimedeanMatrix₂ k (m + 1))
def cf (τ : X → ArchimedeanMatrix₂ k (m + 1)) (e : X) (i : Fin (Module.finrank ℝ (ArchimedeanMatrix₂ k (m + 1)))) (x : X) : ℝ := (bs k m).coord i (Ring.inverse (τ x) * fderiv ℝ τ x e)
theorem bump_cf_mul (h : Bump b τ) (e i) : Bump (fun x => cf τ e i x * b x) τ := bump_mul h fun x hx r =>
  ofRealCLM.contDiff.contDiffAt.comp x (((lin ((bs k m).coord i)).1 r).contDiffAt.comp x ((bump_inv h hx r).mul
    ((((h.2.2 x hx).2 (r + 1)).fderiv_right (by simp)).clm_apply contDiffAt_const)))

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
theorem four (b : X → ℂ) (u) : 𝓕 (fun x => b x • orb w (τ x)) u = fam volume (eb u b) τ w := by
  rw [Real.fourier_eq', fam]
  refine congrArg _ (funext fun x => ?_)
  rw [smul_smul, eb, real_inner_comm]
  congr 3
  simp [lu]; ring

variable [AdeleTopologyProperties k] (H : St_lie k) (hP : ∀ x, dl 0 * (τ x - 1) = τ x - 1)
include H hP
theorem key (h : Bump b τ) (s : IsSmoothVector₃ w) (u e) : (-lu u e) • fam volume (eb u b) τ w = fam volume (eb u fun x => fderiv ℝ b x e) τ w +
    ∑ i, fam volume (eb u fun x => cf τ e i x * b x) τ (der (dl 0 * bs k m i) w) := by
  have p := (parts volume (bump_eb h u) s e).2
  simp only [fam, fderiv_eb h, add_smul, mul_smul] at p
  rw [integral_add (f := fun x => lu u e • eb u b x • orb w (τ x)) ((integrable_bump_smul_orb volume (bump_eb h u) s).smul (lu u e)) (integrable_bump_smul_orb volume (bump_eb (bump_d h e) u) s), integral_smul] at p
  rw [neg_smul, neg_eq_iff_add_eq_zero, ← add_assoc, add_eq_zero_iff_neg_eq]
  refine p.symm.trans ?_
  simp only [fam]
  rw [← integral_finsetSum _ fun i _ => integrable_bump_smul_orb volume (bump_eb (bump_cf_mul h e i) u) ((H.sm _ _ s).1 _)]
  refine congrArg _ (funext fun x => ?_)
  by_cases c : b x = 0
  · simp [eb, c]
  obtain ⟨⟨g, eg⟩, d⟩ := h.2.2 x (subset_tsupport _ c)
  have d1 := ((d 1).differentiableAt (by simp)).hasFDerivAt.sub_const 1
  have d2 := d1.const_mul (dl 0)
  simp only [hP] at d2
  have d3 : dl 0 * fderiv ℝ τ x e = fderiv ℝ τ x e := DFunLike.congr_fun (d2.unique d1) e
  have d4 := inv_P (eg ▸ hP x) d3
  simp only [eb, cf]
  rw [← eg, (H.rt _ w g _ s).2, Ring.inverse_unit, ← d4, ← (bs k m).sum_repr (g.inv * _), Finset.mul_sum]
  simp only [mul_smul_comm, der_sum, map_sum, Finset.smul_sum, map_smul, orb_unit, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by congr 1; simp; ring

theorem decay (N : SobolevNormRules k) (j : ℕ) : ∀ r b, Bump b τ → ∃ C, 0 ≤ C ∧ ∀ w t A u, IsSmoothVector₃ w → ‖t‖ ≤ 1 → IsSobolevNormLe (r + j) t A w →
    IsSobolevNormLe r t (C * A) ((((1 + ‖u‖) ^ j : ℝ) : ℂ) • fam volume (eb u b) τ w) := by
  induction j with
  | zero =>
    intro r b h
    obtain ⟨K, K0, hK⟩ := nbP volume H N h (fun x g e => mirabolic_of_lastDiag_zero_mul (e ▸ hP x)) r
    refine ⟨(∫ x, ‖b x‖) * K, mul_nonneg (integral_nonneg fun _ => norm_nonneg _) K0, fun w t A u s ht a => ?_⟩
    simpa [norm_eb, mul_assoc] using hK _ (bump_eb h u) tsupport_mul_subset_right w t A s ht a
  | succ j ih =>
    intro r b h
    let e := stdOrthonormalBasis ℝ X
    obtain ⟨C, C0, hC⟩ := ih r b h
    choose D D0 hD using fun a => ih r _ (bump_d h (e a))
    choose E E0 hE using fun a i => ih r _ (bump_cf_mul h (e a) i)
    refine ⟨C + ∑ a, (D a + ∑ i, E a i * ‖dl 0 * bs k m i‖), add_nonneg C0 (Finset.sum_nonneg fun a _ => add_nonneg (D0 a)
      (Finset.sum_nonneg fun i _ => mul_nonneg (E0 a i) (norm_nonneg _))), fun w t A u s ht a L c d => ?_⟩
    have s0 := (sm volume H (bump_eb h u) s).1
    have a' := wordNormBound_mono a (r + j).le_succ le_rfl
    have a2 : ∀ i, IsSobolevNormLe (r + j) t (‖dl 0 * bs k m i‖ * A) (der (dl 0 * bs k m i) w) := fun i => by
      have := wordNormBound_deriv (r := r + j) H s a (dl 0 * bs k m i)
      rwa [← mul_assoc, lastDiag_mul_zero] at this
    have s1 := fun a i => smoothVector_smul₃ H (sm volume H (bump_eb (bump_cf_mul h (e a) i) u) ((H.sm _ _ s).1 (dl 0 * bs k m i))).1 ((1 + ‖u‖) ^ j : ℝ)
    have b1 := fun a₁ => wordNormBound_add H (smoothVector_smul₃ H (sm volume H (bump_eb (bump_d h (e a₁)) u) s).1 _) (wd_sum H _ (s1 a₁)).1 (hD a₁ w t A u s ht a')
      (wordNormBound_sum H Finset.univ (s1 a₁) fun i => hE a₁ i _ t _ u ((H.sm _ _ s).1 _) ht (a2 i)) L c d
    have b0 := hC w t A u s ht a' L c d
    simp only [← Finset.smul_sum, ← smul_add, ← key H hP h s, smul_smul] at b1
    simp only [wd_smul H s0, norm_smul, norm_mul, norm_real, Real.norm_of_nonneg (show 0 ≤ (1 + ‖u‖) ^ j by positivity),
      Real.norm_of_nonneg (show 0 ≤ (1 + ‖u‖) ^ (j + 1) by positivity)] at b0 b1 ⊢
    have b2 : ‖u‖ ≤ ∑ a, ‖-lu u (e a)‖ := by
      conv_lhs => rw [← e.sum_repr' u]
      refine norm_sum_le_of_le _ fun a _ => ?_
      simp only [lu, norm_smul, e.orthonormal.1 a, real_inner_comm u, norm_neg, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      gcongr
      simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
    have b3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => b1 a
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul, ← Finset.mul_sum] at b3
    refine le_trans ?_ ((add_le_add b0 b3).trans_eq (by ring))
    rw [← add_mul, pow_succ, mul_add, mul_one]
    gcongr
end KirillovConstruction

end GeneralLinearForms.Growth
