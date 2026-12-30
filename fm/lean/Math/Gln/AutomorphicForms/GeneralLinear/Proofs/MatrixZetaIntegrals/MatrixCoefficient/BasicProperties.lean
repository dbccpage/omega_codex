import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.PeriodFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixCoefficientProperties₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound

theorem unif_ex {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

section mat
variable {R : Type} [CommRing R] {n : ℕ}
theorem scalar_mul_comm₅ (z : Rˣ) (h : GL (Fin n) R) : (blockScalarDiagonal n z : GL (Fin n) R) * h = h * blockScalarDiagonal n z := by
  apply Units.ext
  have e : ((blockScalarDiagonal n z : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = diagonal fun _ => (z : R) := by
    simp [blockScalarDiagonal, Fin.is_lt]
  rw [Units.val_mul, Units.val_mul, e]
  ext a b
  simp [diagonal_mul, mul_diagonal, mul_comm]
end mat

theorem cc {c : ℂ} (hc : ‖c‖ = 1) : c * conj c = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hc]; simp

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

structure IsBoundedAutomorphicUnitary (φ : G k n → ℂ) : Prop where
  bc : Bc φ
  q : IsInvariantRationalUnipotentFromRow n φ
  cen : ∀ z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g

theorem wv {S : Finset (Pl k)} {M : (Ad k)ˣ} {a : Sys k} {φ : G k n → ℂ} (h : MatrixZetaIntegrals.Vec S M a φ) : IsBoundedAutomorphicUnitary φ :=
  ⟨h.bc, h.inv, h.cen⟩

abbrev P0f (φ : G k n → ℂ) (y : G k n) : G k n → ℂ := fun g => φ (g * y) * conj (φ g)

theorem Gf_P0f_of_Wv {φ : G k n → ℂ} (h : IsBoundedAutomorphicUnitary φ) (y : G k n) : IsGoodIntegrand (P0f φ y) := by
  obtain ⟨C, hC⟩ := h.bc.2
  refine ⟨(h.bc.1.comp (continuous_mul_const y)).mul (continuous_conj.comp h.bc.1), fun γ g hγ => ?_,
    ⟨C * C, fun g => ?_⟩, fun x g => ?_⟩
  · simp only [P0f, mul_assoc, h.q γ _ hγ]
  · simp only [P0f]
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hC g) (norm_nonneg _) ((norm_nonneg _).trans (hC g))
  · obtain ⟨c, hc1, hc⟩ := h.cen (RankinSelbergDefinitions.zr k x)
    show φ (blockScalarDiagonal n (RankinSelbergDefinitions.zr k x) * g * y) * conj (φ (blockScalarDiagonal n (RankinSelbergDefinitions.zr k x) * g)) = φ (g * y) * conj (φ g)
    rw [mul_assoc, hc, hc, map_mul]
    linear_combination (φ (g * y) * conj (φ g)) * cc hc1

theorem bc0 (hsl : ReductionTheory.St_sl) (hn : 0 < n) {φ : G k n → ℂ} (h : IsBoundedAutomorphicUnitary φ) : Bc (TranslatedInnerProduct φ φ) := by
  obtain ⟨C, hC⟩ := h.bc.2
  exact boundedContinuous_period_of_bounded_family hsl hn (fun y g => φ (g * y) * conj (φ g)) (fun y => Gf_P0f_of_Wv h y)
    ((h.bc.1.comp (continuous_snd.mul continuous_fst)).mul (continuous_conj.comp (h.bc.1.comp continuous_snd))) (C * C)
    (fun y g => by
      rw [norm_mul]
      simpa using mul_le_mul (hC (g * y)) (hC g) (norm_nonneg _) ((norm_nonneg _).trans (hC 1)))

theorem matrixCoefficient_self_one_ne_zero (hsl : ReductionTheory.St_sl) (hn : 0 < n) {φ : G k n → ℂ} (h : IsBoundedAutomorphicUnitary φ) (hne : φ ≠ 0) : TranslatedInnerProduct φ φ 1 ≠ 0 := by
  obtain ⟨B, hB⟩ := sl_good (k := k) hsl hn
  obtain ⟨C, hC⟩ := h.bc.2
  set F : G k n → ℂ := fun g => ((‖φ g‖ : ℝ) : ℂ) with hF
  have hC' : ∀ g, ‖F g‖ ≤ C := fun g => by simpa [hF] using hC g
  have hG : IsGoodIntegrand F := by
    refine ⟨continuous_ofReal.comp (continuous_norm.comp h.bc.1), fun γ g hγ => by simp only [hF, h.q γ g hγ],
      ⟨C, hC'⟩, fun x g => ?_⟩
    obtain ⟨c, hc1, hc⟩ := h.cen (RankinSelbergDefinitions.zr k x)
    simp only [hF, hc, norm_mul, hc1, one_mul]
  have hF0 : F ≠ 0 := by
    intro h0; apply hne; funext g
    have := congrFun h0 g
    simpa [hF] using this
  have hpos := (hB F hG C hC').2.2.2 hF0
  have e : TranslatedInnerProduct φ φ 1 = per 0 fun g => F g * conj (F g) := by
    simp only [TranslatedInnerProduct, mul_one]
    congr 1; funext g
    simp only [hF, mul_conj, normSq_eq_norm_sq, Complex.norm_real, norm_norm, sq]
  intro h0
  rw [e] at h0
  rw [h0, zero_re] at hpos
  exact lt_irrefl _ hpos

theorem matrixCoefficient_scalar_mul {φ : G k n → ℂ} (h : IsBoundedAutomorphicUnitary φ) (z : (Ad k)ˣ) : ∃ c : ℂ, ∀ g, TranslatedInnerProduct φ φ (blockScalarDiagonal n z * g) = c * TranslatedInnerProduct φ φ g := by
  obtain ⟨c, -, hc⟩ := h.cen z
  refine ⟨c, fun g => ?_⟩
  simp only [TranslatedInnerProduct, period_zero_eq_setIntegral]
  rw [← integral_const_mul]
  congr 1; funext x
  rw [← mul_assoc x, ← scalar_mul_comm₅ z x, mul_assoc (blockScalarDiagonal n z), hc]
  ring

theorem level_matrixCoefficient {S : Set (Pl k)} {M : (Ad k)ˣ} {φ : G k n → ℂ} (h : Lev S M φ) : Lev S M (TranslatedInnerProduct φ φ) := by
  intro y g hy
  simp only [TranslatedInnerProduct]
  congr 1; funext x
  rw [← mul_assoc, h y _ hy]

end GeneralLinearForms.Proofs₂.MatrixCoefficientProperties₂
