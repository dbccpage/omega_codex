import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.CoefficientComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RestrictionType
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.CoefficientBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaVanishingCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

theorem sX (q₀ : ℝ) (hq : 1 < q₀) (σ : ℝ) (X : ℂ) (hX : X ≠ 0) (hXr : ‖X‖ < Real.exp (-σ * Real.log q₀)) :
    ∃ s : ℂ, σ < s.re ∧ (q₀ : ℂ) ^ (-s) = X ∧ ∀ (c : ℂ) (e : ℤ), exp (-(s - c) * e * Real.log q₀) = X ^ e * (exp (c * Real.log q₀)) ^ e := by
  have hL : 0 < Real.log q₀ := Real.log_pos hq
  have hLc : ((Real.log q₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hs : -(-(Complex.log X) / (Real.log q₀ : ℝ)) * (Real.log q₀ : ℝ) = Complex.log X := by field_simp
  refine ⟨-(Complex.log X) / (Real.log q₀ : ℝ), ?_, ?_, fun c e => ?_⟩
  · rw [Complex.div_ofReal_re, Complex.neg_re, Complex.log_re, lt_div_iff₀ hL]
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hX)).2 hXr
    linarith
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q₀ ≠ 0)), ← Complex.ofReal_log (by linarith), mul_comm, hs, Complex.exp_log hX]
  · rw [← mul_zpow, ← Complex.exp_log hX, ← Complex.exp_add, ← Complex.exp_int_mul, Complex.exp_log hX]
    congr 1
    linear_combination (e : ℂ) * hs

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def tr (B : ℝ) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) : GL (Fin n) (v.adicCompletion k) → ℂ := fun g => if ‖Λ g‖ ≤ B then Λ g else 0

theorem tr_bd {B : ℝ} (hB : 0 ≤ B) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (g) : ‖tr B Λ g‖ ≤ B := by
  unfold tr; split_ifs with h
  · exact h
  · simpa using hB

theorem truncation_unipotent_equivariant (B : ℝ) {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (h : ∀ y g, Uni y → Λ (y * g) = psi (ev v (sup 0 y)) * Λ g) :
    ∀ y g, Uni y → tr B Λ (y * g) = psi (ev v (sup 0 y)) * tr B Λ g := by
  intro y g hy
  unfold tr
  rw [h y g hy, norm_mul, GeneralLinearForms.Proofs₂.TestFunctionDecay.norm_psi, one_mul]
  split_ifs <;> simp

theorem truncation_level (B : ℝ) {t : v.adicCompletion k} {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (h : HasLevelAlong v (MonoidHom.id _) t Λ) : HasLevelAlong v (MonoidHom.id _) t (tr B Λ) := by
  intro κ hκ g
  unfold tr
  rw [h κ hκ g]

theorem tr_eq (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (S : Finset (GL (Fin n) (v.adicCompletion k))) : ∀ s ∈ S, tr (∑ s ∈ S, ‖Λ s‖) Λ s = Λ s := by
  intro s hs
  unfold tr
  rw [if_pos (Finset.single_le_sum (f := fun s => ‖Λ s‖) (fun _ _ => norm_nonneg _) hs)]

theorem act_bd (ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ) {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} {B : ℝ} (h : ∀ g, ‖Λ g‖ ≤ B) (g) :
    ‖act ν Λ g‖ ≤ (∑ x ∈ ν.support, ‖ν x‖) * B := by
  unfold act Finsupp.sum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem act_congr (ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ) {Λ Λ' : GL (Fin n) (v.adicCompletion k) → ℂ} (g) (h : ∀ x ∈ ν.support, Λ' (g * x) = Λ (g * x)) :
    act ν Λ' g = act ν Λ g := by
  unfold act
  exact Finsupp.sum_congr fun x hx => by rw [h x hx]

theorem summable_geometric_mul_bounded (X c : ℂ) (hc : ‖X‖ * ‖c‖ < 1) (a : ℕ → ℂ) (C : ℝ) (ha : ∀ j, ‖a j‖ ≤ C) : Summable fun j : ℕ => X ^ j * (c ^ j * a j) := by
  have hg : Summable fun j : ℕ => (‖X‖ * ‖c‖) ^ j * C := (summable_geometric_of_lt_one (by positivity) hc).mul_right C
  refine Summable.of_norm_bounded hg fun j => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (ha j) (by positivity)

end GeneralLinearForms.Proofs₂.GammaVanishingCase
