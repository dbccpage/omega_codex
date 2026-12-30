import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.EventualValue
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.UnitMeans.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.Pair

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.L_k37

namespace GeneralLinearForms.Proofs₂.GammaLimitFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem dgc {R : Type} [CommRing R] (t : Fin n → Rˣ) (y : GL (Fin n) R) (a b : Fin n) : (dg t * y * (dg t)⁻¹).val a b = t a * y.val a b * ((t b)⁻¹ : Rˣ) := by
  show ((diagonal fun i => (t i : R)) * y.val * (diagonal fun i => (((t i)⁻¹ : Rˣ) : R))) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem uni_conj {R : Type} [CommRing R] (t : Fin n → Rˣ) (y : GL (Fin n) R) (hy : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hba
  rw [dgc, hy a b hba]
  split_ifs with h
  · subst h; simp
  · simp

def ee {R : Type} [CommRing R] (i : ℕ) (y : GL (Fin n) R) : R := ∑ a : Fin n, ∑ b : Fin n, if a.val = i ∧ a.val + 1 = b.val then y.val a b else 0

theorem sup_conj {R : Type} [CommRing R] (i : ℕ) (τ : Rˣ) (y : GL (Fin n) R) : SymmetricFunctions.sup i (ai n i τ * y * (ai n i τ)⁻¹) = τ * ee i y + SymmetricFunctions.sup (i + 1) y := by
  unfold SymmetricFunctions.sup ee ai
  simp only [dgc]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : a.val + 1 = b.val
  · rcases lt_trichotomy a.val i with h | h | h
    · have h1 : ¬ i ≤ a.val := by omega
      have h2 : ¬ a.val = i := by omega
      have h3 : ¬ i + 1 ≤ a.val := by omega
      simp [h1, h2, h3]
    · have h1 : i ≤ a.val := by omega
      have h3 : ¬ i + 1 ≤ a.val := by omega
      have h4 : ¬ b.val = i := by omega
      simp [h, h4]
    · have h1 : i ≤ a.val := by omega
      have h2 : ¬ a.val = i := by omega
      have h3 : i + 1 ≤ a.val := by omega
      have h4 : ¬ b.val = i := by omega
      simp [h1, h2, h3, h4, hb]
  · simp [hb]

theorem unitMean_eq_mul_unitMean (μ : Measure (v.adicCompletion k)) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ)
    (g g' : GL (Fin n) (v.adicCompletion k)) (z : ℂ) (j : ℕ) (h : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → F (ai n i (ϖ ^ j * u) * g') = z * F (ai n i (ϖ ^ j * u) * g)) :
    ak v μ ϖ i F g' j = z * ak v μ ϖ i F g j := by
  unfold ak
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  have hms : MeasurableSet {x : v.adicCompletion k | ‖x‖ = 1} := measurableSet_eq_fun continuous_norm.measurable measurable_const
  refine setIntegral_congr_fun hms fun x hx => ?_
  have hx0 : x ≠ 0 := ne0 hx
  simp only [dif_neg hx0]
  exact h (Units.mk0 x hx0) hx

theorem small (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (x : v.adicCompletion k) {ρ₀ : ℝ} (h0 : 0 < ρ₀) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ‖((ϖ ^ j * u : (v.adicCompletion k)ˣ) : v.adicCompletion k) * x‖ ≤ ρ₀ := by
  have hq := GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.q_gt v
  have hq1 : (q v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hq0 : 0 ≤ (q v)⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos h0 (by positivity : 0 < ‖x‖ + 1)) hq1
  refine ⟨N, fun j hj u hu => ?_⟩
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, hu, mul_one, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hb v hϖ]
  have h1 : (q v)⁻¹ ^ j ≤ (q v)⁻¹ ^ N := pow_le_pow_of_le_one hq0 hq1.le hj
  rw [lt_div_iff₀ (by positivity)] at hN
  have h2 : 0 ≤ (q v)⁻¹ ^ j := pow_nonneg hq0 _
  nlinarith [norm_nonneg x]

theorem unitMean_unipotent_mul_eventually (hb : St_bas) (μ : Measure (v.adicCompletion k)) (F : GL (Fin n) (v.adicCompletion k) → ℂ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (i : ℕ)
    {ρ₀ : ℝ} (hch : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ₀) (hty : ∀ y g, Uni y → F (y * g) = psi (ev v (SymmetricFunctions.sup i y)) * F g)
    (y g : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) : ∃ j₀, ∀ j ≥ j₀, ak v μ ϖ i F (y * g) j = psi (ev v (SymmetricFunctions.sup (i + 1) y)) * ak v μ ϖ i F g j := by
  obtain ⟨j₀, h0⟩ := small hb hϖ (ee i y) hch.pos
  refine ⟨j₀, fun j hj => unitMean_eq_mul_unitMean μ F ϖ i g (y * g) _ j fun u hu => ?_⟩
  have e : ai n i (ϖ ^ j * u) * (y * g) = (ai n i (ϖ ^ j * u) * y * (ai n i (ϖ ^ j * u))⁻¹) * (ai n i (ϖ ^ j * u) * g) := by group
  rw [e, hty (ai n i (ϖ ^ j * u) * y * (ai n i (ϖ ^ j * u))⁻¹) _ (uni_conj _ y hy), sup_conj, hch.add, hch.one _ (h0 j hj u hu), one_mul]

end GeneralLinearForms.Proofs₂.GammaLimitFunction
