import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SpectralBounds.Restriction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.EigenfunctionDerivativeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem half {n : ℕ} (M : Fin n → Fin n → ℝ) (hs : ∀ a b, M a b = M b a) (h0 : ∀ a, ∑ b, M a b = 0) :
    2 * ∑ a, ∑ b with a < b, M a b + ∑ a, M a a = 0 := by
  have h1 : ∀ a, ∑ b, M a b = ∑ b with a < b, M a b + ∑ b with b < a, M a b + M a a := by
    intro a
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    have : M a a = ∑ b, if b = a then M a b else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.not_gt, h.ne']
    · subst h; simp
    · simp [h, h.not_gt, h.ne]
  have h2 : ∑ a, ∑ b with b < a, M a b = ∑ a, ∑ b with a < b, M a b := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hs]
  have h3 : ∑ a, ∑ b, M a b = 0 := Finset.sum_eq_zero fun a _ => h0 a
  simp only [h1, Finset.sum_add_distrib] at h3
  rw [h2] at h3
  linarith

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem itg [IsFiniteMeasure (mu0 k n)] {F F' : G k n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) (h' : IsBoundedAutomorphicScalarFixed F') :
    Integrable (fun g => F g * conj (F' g)) (mu0 k n) := by
  obtain ⟨B, hB⟩ := h.2.1
  obtain ⟨B', hB'⟩ := h'.2.1
  refine Integrable.of_bound (h.1.mul (continuous_conj.comp h'.1)).aestronglyMeasurable (B * B')
    (Eventually.of_forall fun g => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (hB g) (hB' g) (norm_nonneg _) ((norm_nonneg _).trans (hB g))

theorem pairing_self_eq_normSq (F : G k n → ℂ) : ip F F = (n2 F : ℂ) := by
  unfold ip n2
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [Complex.mul_conj']
  push_cast; rfl

theorem pairing_conj_symm (F F' : G k n → ℂ) : ip F' F = conj (ip F F') := by
  unfold ip
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp [mul_comm]

theorem n2_nonneg (F : G k n → ℂ) : 0 ≤ n2 F := integral_nonneg fun g => by positivity

theorem sum_pairing_eq_integral [IsFiniteMeasure (mu0 k n)] {ι : Type} (s : Finset ι) (F : ι → G k n → ℂ) (w : G k n → ℂ)
    (hF : ∀ i, IsBoundedAutomorphicScalarFixed (F i)) (hw : IsBoundedAutomorphicScalarFixed w) : ∑ i ∈ s, ip (F i) w = ∫ g, (∑ i ∈ s, F i g) * conj (w g) ∂mu0 k n := by
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => itg (hF i) hw]; rfl

end GeneralLinearForms.GodementJacquet.EigenfunctionDerivativeBound
