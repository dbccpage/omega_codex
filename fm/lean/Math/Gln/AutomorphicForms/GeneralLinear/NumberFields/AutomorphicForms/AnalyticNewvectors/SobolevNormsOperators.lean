import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.DerivativeWords

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace DerivativeNormBounds
open DerivativeWords
theorem norm_one_archAlgebra : ‖(1 : EE k)‖ = 1 := by simp [mixedEmbedding.norm_eq_sup'_normAtPlace]
theorem norm_lastDiag_le {t : EE k} {K : ℝ} (h : ‖t‖ ≤ K) (h1 : 1 ≤ K) : ‖(dl t : ArchimedeanMatrix₂ k (m + 1))‖ ≤ K := by
  rw [dl, linfty_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  split_ifs
  exacts [h, norm_one_archAlgebra.trans_le h1]
theorem lastDiag_mul (t u : EE k) : (dl t * dl u : ArchimedeanMatrix₂ k (m + 1)) = dl (t * u) := by
  simp only [dl, diagonal_mul_diagonal]; congr 1; ext1 i; split_ifs <;> simp
theorem lastDiag_one_eq_one : (dl 1 : ArchimedeanMatrix₂ k (m + 1)) = 1 := by simp [dl]
theorem norm_one_archimedeanMatrix : ‖(1 : ArchimedeanMatrix₂ k (m + 1))‖ = 1 := by
  rw [← diagonal_one, linfty_opNorm_diagonal, pi_norm_const, norm_one_archAlgebra]
theorem mul_le {X Y : ArchimedeanMatrix₂ k n} {K : ℝ} (h : ‖Y‖ ≤ K) (hX : ‖X‖ ≤ 1) : ‖Y * X‖ ≤ K :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hX).trans h)
theorem mir {p : GL (Fin (m + 1)) (EE k)} {t : EE k} (ht : ‖t‖ ≤ 1) (h : IsUnipotentFromRow m p ∨ t = 1) : ∃ q : ArchimedeanMatrix₂ k (m + 1), ‖q‖ ≤ ‖p.val‖ + 1 ∧ p.val * dl t = dl t * q := by
  rcases h with h | rfl
  swap
  · exact ⟨p.val, by linarith, by simp [lastDiag_one_eq_one]⟩
  refine ⟨dl 0 * p.val * dl t + diagonal fun i => if i = Fin.last m then 1 else 0, norm_add_le_of_le (mul_le ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_lastDiag_le (by simp) le_rfl))) (norm_lastDiag_le ht le_rfl)) ?_, ?_⟩
  · rw [linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    split_ifs <;> simp [norm_one_archAlgebra]
  · refine Matrix.ext fun i j => ?_
    simp only [dl, mul_diagonal, diagonal_mul, Matrix.add_apply, diagonal_apply]
    by_cases hi : i = Fin.last m
    · subst hi
      rw [h _ j le_rfl (Fin.le_last j)]
      by_cases hj : Fin.last m = j
      · simp [hj]
      · simp [hj]
    · simp [hi]
theorem inv_le (t : (Ad k)ˣ) (h : t.val ∈ box 1) : ‖pinf t.inv‖ ≤ Real.exp (-ln t) ∧ 1 ≤ Real.exp (-ln t) := by
  have e : pinf t.val * pinf t.inv = 1 := by rw [← map_mul, t.val_inv, map_one]
  suffices a : ‖pinf t.inv‖ ≤ Real.exp (-ln t) from ⟨a, by
    have := norm_mul_le (pinf t.val) (pinf t.inv)
    rw [e, norm_one_archAlgebra] at this
    exact this.trans ((mul_le_of_le_one_left (norm_nonneg _) h.1).trans a)⟩
  have h1 : ∀ w, mixedEmbedding.normAtPlace w (pinf t.val) ≤ 1 := fun w =>
    ((Finset.le_sup' (fun w => mixedEmbedding.normAtPlace w (pinf t.val)) (Finset.mem_univ w)).trans_eq (mixedEmbedding.norm_eq_sup'_normAtPlace _).symm).trans h.1
  have h0 := fun w => mixedEmbedding.normAtPlace_nonneg w (pinf t.val)
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ => ?_
  have e' : mixedEmbedding.normAtPlace w (pinf t.val) * mixedEmbedding.normAtPlace w (pinf t.inv) = 1 := by rw [← map_mul, e, map_one]
  rw [Real.exp_neg, eq_inv_of_mul_eq_one_right e']
  refine inv_anti₀ (Real.exp_pos _) ?_
  rw [GeneralLinearForms.Proofs₂.DiagonalHeightBound.exp_logIdeleNorm_eq_prod (GeneralLinearForms.Main.Top.adelic_analysis_basis_statement k)]
  have f1 : ∏ᶠ v : Pl k, ‖pv v t.val‖ ≤ 1 := (finprod_induction (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) ⟨zero_le_one, le_rfl⟩
    (fun x y a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) fun v => ⟨norm_nonneg _, h.2 v⟩).2
  refine (mul_le_of_le_one_right (mixedEmbedding.norm_nonneg _) f1).trans ?_
  rw [mixedEmbedding.norm_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  exact (mul_le_of_le_one_right (pow_nonneg (h0 w) _) (Finset.prod_le_one₀ (fun v _ => pow_nonneg (h0 v) _) fun v _ => pow_le_one₀ (h0 v) (h1 v))).trans
    (pow_le_of_le_one (h0 w) (h1 w) InfinitePlace.mult_ne_zero)

variable [AdeleTopologyProperties k] (H : St_lie k)
include H
theorem pass {T : AdelicBoundedContinuous k (m + 1) → AdelicBoundedContinuous k (m + 1)} {c K : ℝ} {t u : EE k} (c0 : 0 ≤ c) (K1 : 1 ≤ K) (hT : ∀ φ, ‖T φ‖ ≤ c * ‖φ‖)
    (h : ∀ X : ArchimedeanMatrix₂ k (m + 1), ‖X‖ ≤ 1 → ∃ Y : ArchimedeanMatrix₂ k (m + 1), ‖Y‖ ≤ K ∧ ∀ φ, IsSmoothVector₃ φ → der (dl u * X) (T φ) = T (der (dl t * Y) φ)) (r : ℕ) :
    ∀ φ A, IsSmoothVector₃ φ → IsSobolevNormLe r t A φ → IsSobolevNormLe r u (c * K ^ r * A) (T φ) := by
  have b : ∀ (r : ℕ) φ A, IsSobolevNormLe r t A φ → ‖T φ‖ ≤ c * K ^ r * A := fun r φ A a => (hT φ).trans
    (mul_le_mul (le_mul_of_one_le_right c0 (one_le_pow₀ K1)) (norm_le_of_sobolevBound a) (norm_nonneg _) (by positivity))
  induction r with
  | zero => exact fun φ A _ a => wordNormBound_zero_of_norm_le (b 0 φ A a)
  | succ r ih =>
    refine fun φ A s a => wordNormBound_succ (b _ φ A a) fun X hX => ?_
    obtain ⟨Y, y1, y2⟩ := h X hX
    rw [y2 φ s]
    refine wordNormBound_mono (ih _ _ ((H.sm _ _ s).1 _) (wordNormBound_deriv H s a Y)) le_rfl ?_
    have := nonneg_of_sobolevBound a
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    gcongr
theorem ex (r : ℕ) : ∀ φ : AdelicBoundedContinuous k (m + 1), IsSmoothVector₃ φ → ∃ A, IsSobolevNormLe r 1 A φ := by
  induction r with
  | zero => exact fun φ _ => ⟨_, wordNormBound_zero_of_norm_le le_rfl⟩
  | succ r ih =>
    intro φ s
    let e := Module.finBasis ℝ (ArchimedeanMatrix₂ k (m + 1))
    choose A hA using fun i => ih _ ((H.sm _ _ s).1 (e i))
    choose K K0 hK using fun i => (lin (e.coord i)).2
    refine ⟨max ‖φ‖ (∑ i, K i * A i), wordNormBound_succ (le_max_left _ _) fun X hX => ?_⟩
    rw [lastDiag_one_eq_one, one_mul, ← e.sum_repr X, der_sum]
    refine wordNormBound_mono (wordNormBound_sum H _ (fun i => smoothVector_smul₃ H ((H.sm _ _ s).1 _) _) fun i => wordNormBound_smul H ((H.sm _ _ s).1 _) (hA i) _) le_rfl
      (le_max_of_le_right (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (nonneg_of_sobolevBound (hA i))))
    rw [norm_real]
    exact (hK i X).trans (mul_le_of_le_one_right (K0 i) hX)
end DerivativeNormBounds

end GeneralLinearForms.Growth
