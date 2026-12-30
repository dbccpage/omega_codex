import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.UnramifiedTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel blockDiag_mul₄ blockDiag_one₃ exists_blockDiag_mul_unipotent_eq)

theorem finsum_finsum_eq_mul_of_separable {X Y : Type} (s : Set X) (t : Set Y) (hs : s.Finite) (ht : t.Finite) (A : X → ℂ) (B : Y → ℂ) (C : ℂ) (T : X → Y → ℂ)
    (hT : ∀ x ∈ s, ∀ y ∈ t, T x y = C * A x * B y) : ∑ᶠ x ∈ s, ∑ᶠ y ∈ t, T x y = C * (∑ᶠ x ∈ s, A x) * ∑ᶠ y ∈ t, B y := by
  have e1 : ∀ x ∈ s, ∑ᶠ y ∈ t, T x y = C * A x * ∑ᶠ y ∈ t, B y := by
    intro x hx
    rw [finsum_mem_congr rfl (hT x hx), finsum_mem_eq_finite_toFinset_sum _ ht, finsum_mem_eq_finite_toFinset_sum _ ht, Finset.mul_sum]
  rw [finsum_mem_congr rfl e1, finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, Finset.mul_sum, Finset.sum_mul]

theorem arith (L : ℝ) (s Q z : ℂ) (hs : s = exp (L / 2)) (hQ : Q = exp L) (i l p1 p2 : ℕ) (h1 : p1 ≤ i) (h2 : p2 ≤ l) :
    Q ^ (p1 * (l - p2)) * exp (((-(l : ℂ) * p1 + i * p2) / 2 + z * p2) * L) * s ^ (p1 * (i - p1)) * s ^ (p2 * (l - p2)) =
      s ^ ((p1 + p2) * (i + l - (p1 + p2))) * (exp (L * z)) ^ p2 := by
  subst hs hQ
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub (show p1 + p2 ≤ i + l by omega)]
  ring

theorem q_exp {k : Type} [Field k] [NumberField k] (hq : NumberFieldPlaces.St_q1) (u : Pl k) (z : ℂ) :
    ((√(q u) : ℝ) : ℂ) = exp ((Real.log (q u) : ℝ) / 2) ∧ ((q u : ℝ) : ℂ) = exp (Real.log (q u) : ℝ) ∧ ((q u : ℝ) : ℂ) ^ z = exp ((Real.log (q u) : ℝ) * z) := by
  have h0 : 0 < q u := lt_of_lt_of_le two_pos ((hq k).1 u)
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0]; push_cast; congr 1; ring
  · rw [← Complex.ofReal_exp, Real.exp_log h0]
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h0.ne'), Complex.ofReal_log h0.le]

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem section_eq_zero_of_not_exists_decomposition (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (g : G k (i + l)) (hg : ¬ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g) :
    sec S M b Φ Φ' z g = 0 := by
  unfold sec; rw [dif_neg hg]

theorem section_mul_maximalCompact (hc : St_cmp) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ') (u : Pl k) (hu : u ∉ S)
    (x : GL (Fin (i + l)) (u.adicCompletion k)) (hx : x ∈ KO u (i + l)) (g : G k (i + l)) : sec S M b Φ Φ' z (g * finitePlaceEmbedding u x) = sec S M b Φ Φ' z g := by
  by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g
  · obtain ⟨D, hD, rfl⟩ := hg
    obtain ⟨o1, o2⟩ := okK hc S u hu D hD x hx
    rw [← o2, hF k i l S M b Φ Φ' z hS _ o1, hF k i l S M b Φ Φ' z hS D hD]
    rfl
  · rw [section_eq_zero_of_not_exists_decomposition S M b Φ Φ' z g hg, section_eq_zero_of_not_exists_decomposition]
    rintro ⟨D, hD, e⟩
    obtain ⟨o1, o2⟩ := okK hc S u hu D hD x⁻¹ (inv_mem hx)
    refine hg ⟨_, o1, ?_⟩
    rw [o2, e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end GeneralLinearForms.Proofs₂.SectionSatakeParameters
