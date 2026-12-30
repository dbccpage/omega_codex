import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DecayAuxiliaryLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.NearIdentityTestVectors

theorem main : AdelicBasicFactsHold → EigenvectorFromZeros.St_dif := by
  intro kit k _ _ _ _ m F r N M cF hS hL
  obtain ⟨C, hC⟩ := hS N
  refine ⟨max C 0, fun ι _ U g₁ ε cU hU h0 hε hx => ?_⟩
  have A := kit.avg k ι
  have Cm := kit.cmp k (m + 1)
  have hh1 : 0 ≤ hh g₁ ^ r := pow_nonneg (zero_le_one.trans ((kit.ht k (m + 1)).one g₁).1) r
  have U0 : U 0 = 1 := by
    have := hU 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  have hpow : ∀ (j : ℕ) x, U (j • x) = U x ^ j := fun j x => by
    induction j with
    | zero => rw [zero_smul, pow_zero, U0]
    | succ j ih => rw [succ_nsmul, hU, ih, pow_succ]
  have bD : ∀ x ∈ Set.univ.pi fun _ : ι => D0 k, ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * F (U (j • x) * g₁)‖ ≤ max C 0 * ε ^ N * hh g₁ ^ r := fun x hxm => by
    obtain ⟨y, κ, hy, hκ, e⟩ := hx x hxm
    have e' : U x * g₁ = g₁ * (jE y * κ) := by rw [← e]; group
    have p1 : ∀ j : ℕ, U x ^ j * g₁ = g₁ * (jE y * κ) ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, mul_assoc, e', ← mul_assoc, ih, mul_assoc, ← pow_succ]
    have cm : Commute (jE y) κ := ClosurePreservation.comm kit.cmp (Or.inr (infinite_component_eq_one_of_near_zero hκ)) fun w => Or.inl ((Cm.jE y).2 w)
    have nk : ∀ j : ℕ, Near Set.univ 0 M (κ ^ j) := fun j => by
      induction j with
      | zero => rw [pow_zero]; exact near_one _ _
      | succ j ih => rw [pow_succ]; exact near_mul Cm ih hκ
    have p2 : ∀ j : ℕ, F (U (j • x) * g₁) = F (g₁ * jE (y ^ j)) := fun j => by
      rw [hpow, p1, cm.mul_pow, ← mul_assoc, hL _ _ (nk j), map_pow]
    simp only [p2]
    refine (hC y g₁ (hy.trans hε)).trans ?_
    have h1 : C * ‖y.val - 1‖ ^ N ≤ max C 0 * ε ^ N :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg _) N)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy N) (le_max_right C 0))
    exact mul_le_mul_of_nonneg_right h1 hh1
  have pr := A.prob
  have m1 : (muP k ι).real (Set.univ.pi fun _ : ι => D0 k) = 1 := by
    have := pr.measure_univ
    rw [Measure.restrict_apply_univ] at this
    simp [Measure.real, this]
  have fin : muP k ι (Set.univ.pi fun _ : ι => D0 k) < ⊤ := by
    have := pr.measure_univ
    rw [Measure.restrict_apply_univ] at this
    rw [this]; exact ENNReal.one_lt_top
  have cj : ∀ j : ℕ, Continuous fun x : ι → Ad k => F (U (j • x) * g₁) := fun j =>
    cF.comp ((cU.comp (continuous_const_smul j)).mul continuous_const)
  have avgD : avg (fun x : ι → Ad k => ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * F (U (j • x) * g₁)) = F g₁ := by
    unfold avg
    rw [integral_finset_sum _ fun j _ => (A.int _ (cj j)).const_mul _]
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_smul, U0]
      rw [setIntegral_const, m1, one_smul]
    · intro j _ hj
      rw [integral_const_mul]
      have := h0 j (Nat.pos_of_ne_zero hj)
      unfold avg at this
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h
  rw [← avgD]
  have := norm_setIntegral_le_of_norm_le_const fin bD
  rw [m1, mul_one] at this
  exact this

end GeneralLinearForms.Proofs₂.DecayAuxiliaryLemma
