import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesEmbedding.Part03
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.LabelledSeries.Part02
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.ConeInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.LocalField.UniformiserNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockScalarDiagonalMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem one_unit (B : AdeleComponentProperties k) (x : v.adicCompletion k) (hlt : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have a1 : ‖x‖ ≤ 1 := by
    have := ((B.nrm v (x - 1)).2.2 1).2
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hlt.le le_rfl)
  have a2 : 1 ≤ ‖x‖ := by
    by_contra hcon
    have hx2 : ‖x‖ < 1 := not_le.mp hcon
    have := ((B.nrm v x).2.2 (-(x - 1))).2
    rw [show x + -(x - 1) = 1 by ring, norm_one, norm_neg] at this
    exact absurd this (not_le.mpr (max_lt hx2 hlt))
  linarith

def D (a : Fin n) (u : (v.adicCompletion k)ˣ) : GL (Fin n) (v.adicCompletion k) := dg fun b => if b = a then u else 1

theorem D_one (a : Fin n) : D a (1 : (v.adicCompletion k)ˣ) = 1 := by
  apply Units.ext
  show diagonal _ = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k))
  rw [← diagonal_one]; congr 1; funext b; simp

theorem D_cont (a : Fin n) : Continuous (D (v := v) (k := k) a) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun u : (v.adicCompletion k)ˣ => diagonal fun b => (((if b = a then u else 1 : (v.adicCompletion k)ˣ)) : v.adicCompletion k)
    refine Continuous.matrix_diagonal (continuous_pi fun b => ?_)
    by_cases h : b = a
    · simpa [h] using Units.continuous_val
    · simpa [h] using continuous_const
  · show Continuous fun u : (v.adicCompletion k)ˣ => diagonal fun b => ((((if b = a then u else 1 : (v.adicCompletion k)ˣ))⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)
    refine Continuous.matrix_diagonal (continuous_pi fun b => ?_)
    by_cases h : b = a
    · simpa [h, Function.comp_def] using Units.continuous_val.comp (continuous_inv (G := (v.adicCompletion k)ˣ))
    · simpa [h] using continuous_const

theorem apply_mul_diagonal_eq_prod_char_mul (hc : St_cmp) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} {φ : G k n → ℂ} (h : IwX v t ξ φ)
    (d : Fin n → (v.adicCompletion k)ˣ) (hd : ∀ a, ‖(d a).val‖ = 1) (y : G k n) :
    φ (y * finitePlaceEmbedding v (dg d)) = ((∏ a : Fin n, ξ a (d a) : ℂˣ) : ℂ) * φ y := by
  refine h (dg d) (TorusLaurentExpansion.diagonal_mem_maximalCompact hc v d hd) d (fun a => ?_) (fun a b hab => ?_) y
  · show diagonal _ a a = _
    simp
  · have : (dg d : GL (Fin n) (v.adicCompletion k)).val a b = 0 := by
      show diagonal _ a b = _
      exact diagonal_apply_ne _ (ne_of_gt hab)
    rw [this, norm_zero]; exact norm_nonneg _

theorem triv (hq : NumberFieldPlaces.St_q1) (B : AdeleComponentProperties k) (hc : St_cmp) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k}
    {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} {φ : G k n → ℂ} (h0 : φ ≠ 0) (h : IwX v t ξ φ)
    (ho : IsOpen {x | ∀ g, φ (g * finitePlaceEmbedding v x) = φ g}) (r : ℕ) :
    ∃ r', r ≤ r' ∧ ∀ (a : Fin n) (u : (v.adicCompletion k)ˣ), ‖u.val - 1‖ ≤ ‖ϖ.val ^ r'‖ → ξ a u = 1 := by
  have e1 : ∀ᶠ u : (v.adicCompletion k)ˣ in 𝓝 1, ∀ a : Fin n, D a u ∈ {x | ∀ g, φ (g * finitePlaceEmbedding v x) = φ g} := by
    rw [Filter.eventually_all]
    intro a
    refine (D_cont a).continuousAt.eventually_mem (ho.mem_nhds ?_)
    rw [D_one]; intro g; simp
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.eventually_comap, Units.val_one, Metric.eventually_nhds_iff] at e1
  obtain ⟨ε, hε, e2⟩ := e1
  have hl := (UniformiserNorm₂.nrm_unif hq B hϖ).2
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_min hε one_pos) hl
  obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
    by_contra hcon; push Not at hcon; exact h0 (funext hcon)
  refine ⟨r + m, Nat.le_add_right _ _, fun a u hu => ?_⟩
  have hu2 : ‖u.val - 1‖ < min ε 1 := by
    refine lt_of_le_of_lt (hu.trans ?_) hm
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hl.le (Nat.le_add_left _ _)
  have f1 := e2 (y := u.val) (by rw [dist_eq_norm]; exact hu2.trans_le (min_le_left _ _)) u rfl a y
  have hu1 : ‖u.val‖ = 1 := one_unit B _ (hu2.trans_le (min_le_right _ _))
  have f2 := apply_mul_diagonal_eq_prod_char_mul hc h (fun b => if b = a then u else 1) (fun b => by split_ifs <;> simp [hu1]) y
  have f3 : (∏ b : Fin n, ξ b (if b = a then u else 1)) = ξ a u := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro hh; exact absurd (Finset.mem_univ a) hh
  rw [f3] at f2
  have f4 : φ y = ((ξ a u : ℂˣ) : ℂ) * φ y := f1.symm.trans f2
  apply Units.ext
  have := mul_right_cancel₀ hy ((one_mul (φ y)).trans f4)
  rw [← this]; rfl

theorem partialDiagonal_eq_diagonal_ite (i : ℕ) (u : (v.adicCompletion k)ˣ) : (blockScalarDiagonal i u : GL (Fin n) (v.adicCompletion k)) = dg fun a => if a.val < i then u else 1 := by
  apply Units.ext
  show diagonal _ = diagonal _
  congr 1; funext a; by_cases h : a.val < i <;> simp [h]

theorem partialDiagonal_mul_adicCompletion (i : ℕ) (a b : (v.adicCompletion k)ˣ) : (blockScalarDiagonal i (a * b) : GL (Fin n) (v.adicCompletion k)) = blockScalarDiagonal i a * blockScalarDiagonal i b := by
  apply Units.ext
  show diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1; funext c; by_cases h : c.val < i <;> simp [h]

end GeneralLinearForms.Proofs₂.BlockScalarDiagonalMatrices
