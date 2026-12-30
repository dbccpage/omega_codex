import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliOperator.Intertwining

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.CapelliIntertwining

theorem coef (n : ℕ) (l : Multiset ℂ) (hl : l.card = n) (t : ℕ → ℂ) (φ : ℂ)
    (h : ∀ u : ℂ, ∑ i ∈ Finset.range (n + 1), u ^ (n - i) * t i = (l.map (u + ·)).prod * φ) :
    ∀ i ≤ n, t i = l.esymm i * φ := by
  subst hl
  have hP : (∑ i ∈ Finset.range (l.card + 1),
      Polynomial.C (t i - l.esymm i * φ) * Polynomial.X ^ (l.card - i)) = 0 := by
    apply Polynomial.funext
    intro u
    have h2 := congrArg (Polynomial.eval u) (Multiset.prod_X_add_C_eq_sum_esymm l)
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h2
    simp only [Function.comp_def, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow] at h2
    have h1 := h u
    rw [h2, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by ring
  intro i hi
  have := congrArg (fun p => Polynomial.coeff p (l.card - i)) hP
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · rw [if_pos rfl] at this
    exact sub_eq_zero.1 this
  · intro j hj hne
    rw [if_neg]
    have := Finset.mem_range.1 hj
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem es (l : Multiset ℂ) (i : ℕ) (h : l.card < i) : l.esymm i = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem es1 (l : Multiset ℂ) : l.esymm 1 = l.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]

def rho (n : ℕ) (b : Fin n) : ℝ := ((n : ℝ) - 1) / 2 - b.val
def cc (n : ℕ) (a : Fin n) : ℝ :=
  ∑ b, (if a < b then rho n b else 0) + ∑ b, (if b < a then rho n b else 0)
def rr (n : ℕ) : ℝ := ∑ a, ∑ b with a < b, rho n a * rho n b

theorem rho_c (n : ℕ) (b : Fin n) : ((n : ℂ) - 1) / 2 - b.val = (rho n b : ℂ) := by
  simp [rho]

theorem rho_sum (n : ℕ) : ∑ b, rho n b = 0 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) = m * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp only [rho, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n, h]
  ring

theorem comb (n : ℕ) (W : Fin n → ℂ) (D : Fin n → Fin n → ℂ) (φ : ℂ) :
    ∑ a, ∑ b with a < b, (D a b + ((rho n b : ℂ) * W a + (rho n a : ℂ) * W b) + (rho n a : ℂ) * (rho n b : ℂ) * φ) =
      ∑ a, ∑ b with a < b, D a b + ∑ a, (cc n a : ℂ) * W a + (rr n : ℂ) * φ := by
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ b with a < b, (rho n a : ℂ) * W b =
      ∑ a, (∑ b, if b < a then (rho n b : ℂ) else 0) * W a := by
    simp only [Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have e2 : ∑ a, ∑ b with a < b, (rho n b : ℂ) * W a =
      ∑ a, (∑ b, if a < b then (rho n b : ℂ) else 0) * W a := by
    simp only [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have e3 : ∑ a, ∑ b with a < b, (rho n a : ℂ) * rho n b * φ = (rr n : ℂ) * φ := by
    simp only [rr, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  have e4 : ∀ a, (cc n a : ℂ) = (∑ b, if a < b then (rho n b : ℂ) else 0) +
      ∑ b, if b < a then (rho n b : ℂ) else 0 := by
    intro a
    simp only [cc, Complex.ofReal_add, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
  rw [e1, e2, e3]
  simp only [e4, add_mul, Finset.sum_add_distrib]

section sm
variable (h1 : ConverseTheoremPreliminaries.St_r1) (n : ℕ)

def ShiftedElementaryDerivative (a b : Fin n) : Module.End ℂ (SmoothFunctionSubmodule₂ h1 n) :=
  ElementaryDerivative h1 n a b + if a = b then algebraMap ℂ (Module.End ℂ (SmoothFunctionSubmodule₂ h1 n)) (((n : ℂ) - 1) / 2 - b.val) else 0

theorem shiftedElementaryDerivative_diag (a : Fin n) (f : SmoothFunctionSubmodule₂ h1 n) : ShiftedElementaryDerivative h1 n a a f = ElementaryDerivative h1 n a a f + (rho n a : ℂ) • f := by
  rw [ShiftedElementaryDerivative, if_pos rfl, LinearMap.add_apply, Module.algebraMap_end_apply, rho_c]

theorem shiftedElementaryDerivative_of_ne (a b : Fin n) (h : a ≠ b) : ShiftedElementaryDerivative h1 n a b = ElementaryDerivative h1 n a b := by
  rw [ShiftedElementaryDerivative, if_neg h, add_zero]

theorem ev2 (a b : Fin n) (hab : a < b) (f : SmoothFunctionSubmodule₂ h1 n) (x : GL (Fin n) ℝ) :
    ((ShiftedElementaryDerivative h1 n a a * ShiftedElementaryDerivative h1 n b b - ShiftedElementaryDerivative h1 n b a * ShiftedElementaryDerivative h1 n a b) f).1 x =
      (wd [(a, a), (b, b)] f.1 x - wd [(b, a), (a, b)] f.1 x) +
        ((rho n b : ℂ) * wd [(a, a)] f.1 x + (rho n a : ℂ) * wd [(b, b)] f.1 x) +
        (rho n a : ℂ) * (rho n b : ℂ) * f.1 x := by
  rw [shiftedElementaryDerivative_of_ne h1 n a b hab.ne, shiftedElementaryDerivative_of_ne h1 n b a hab.ne']
  simp only [LinearMap.sub_apply, Module.End.mul_apply, shiftedElementaryDerivative_diag, map_add, map_smul, Submodule.coe_sub,
    Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, elementaryDerivative_val]
  show wd [(a, a), (b, b)] f.1 x + _ + _ - wd [(b, a), (a, b)] f.1 x = _
  ring

theorem ev1 (a : Fin n) (f : SmoothFunctionSubmodule₂ h1 n) (x : GL (Fin n) ℝ) :
    (ShiftedElementaryDerivative h1 n a a f).1 x = wd [(a, a)] f.1 x + (rho n a : ℂ) * f.1 x := by
  rw [shiftedElementaryDerivative_diag]
  rfl
end sm

theorem main : ConverseTheoremPreliminaries.St_r1 → ColumnDeterminantCoefficients₂ → CasimirEigenvalueFormula := by
  intro h1 h2 n
  refine ⟨cc n, rr n, fun f l hI x => ?_⟩
  obtain ⟨hc, hs, hcap⟩ := hI
  obtain ⟨T, hT, -, hT1, hT2⟩ := h2 (Module.End ℂ (SmoothFunctionSubmodule₂ h1 n)) n (ElementaryDerivative h1 n) (ShiftedElementaryDerivative h1 n) (fun _ _ => rfl)
  have hco := coef n l hc (fun i => (T i ⟨f, hs⟩).1 x) (f x) (fun u => by
    rw [← hcap u x]
    refine Eq.trans ?_ (cap_eq h1 n u ⟨f, hs⟩ x).symm
    rw [hT u, ← ev_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl)
  have k1 : (T 1 ⟨f, hs⟩).1 x = ∑ a, wd [(a, a)] f x := by
    rw [hT1, ← ev_apply, map_sum]
    simp only [ev_apply, ev1, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, rho_sum, Complex.ofReal_zero, zero_mul, add_zero]
  have k2 : (T 2 ⟨f, hs⟩).1 x = ∑ a, ∑ b with a < b, (wd [(a, a), (b, b)] f x - wd [(b, a), (a, b)] f x) +
      ∑ a, (cc n a : ℂ) * wd [(a, a)] f x + (rr n : ℂ) * f x := by
    rw [hT2, ← ev_apply, map_sum, ← comb]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ev_apply, ev2 h1 n a b (Finset.mem_filter.1 hb).2]
  have g1 : (T 1 ⟨f, hs⟩).1 x = l.esymm 1 * f x := by
    rcases Nat.lt_or_ge n 1 with h | h
    · rw [es l 1 (by omega), zero_mul, k1]
      exact Finset.sum_eq_zero fun a _ => absurd a.2 (by omega)
    · exact hco 1 h
  have g2 : (T 2 ⟨f, hs⟩).1 x = l.esymm 2 * f x := by
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [es l 2 (by omega), zero_mul, hT2, ← ev_apply, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have := Fin.lt_def.1 (Finset.mem_filter.1 hb).2
      have := b.2
      omega
    · exact hco 2 h
  refine ⟨by rw [← k1, g1, es1], ?_⟩
  rw [sub_mul, ← g2, k2]
  ring

end GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂
