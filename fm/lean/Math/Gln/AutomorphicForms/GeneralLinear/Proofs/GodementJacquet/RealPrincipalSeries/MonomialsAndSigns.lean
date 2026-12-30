import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealPrincipalSeries.OrthogonalGroupIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalReproducingKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

abbrev MatrixExponent (n : ℕ) : Type := (Fin n × Fin n) →₀ ℕ
def mo (m : MatrixExponent n) (x : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∏ p : Fin n × Fin n, x p.1 p.2 ^ m p

section
variable (s : Finset (MatrixExponent n))

def TT (c : s → ℂ) (x : Matrix (Fin n) (Fin n) ℝ) : ℂ := ∑ m : s, c m * (mo m.1 x : ℂ)
def MonomialSum (c : s → ℂ) : Pol n := ∑ m : s, MvPolynomial.monomial m.1 (c m)

theorem evM_monomialSum (c : s → ℂ) (x : Matrix (Fin n) (Fin n) ℝ) : evM (MonomialSum s c) x = TT s c x := by
  simp only [evM, MonomialSum, map_sum, MvPolynomial.eval_monomial, TT, mo]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; push_cast; rfl

theorem ev_P (P : Pol n) (h : P.support ⊆ s) (x : Matrix (Fin n) (Fin n) ℝ) : evM P x = TT s (fun m => P.coeff m.1) x := by
  rw [evM, MvPolynomial.eval_eq', TT, Finset.sum_coe_sort s (fun m => P.coeff m * (mo m x : ℂ)),
    Finset.sum_subset h (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul])]
  exact Finset.sum_congr rfl fun m _ => by simp [mo]

theorem TT_add (c c' : s → ℂ) (x : Matrix (Fin n) (Fin n) ℝ) : TT s (c + c') x = TT s c x + TT s c' x := by
  simp [TT, add_mul, Finset.sum_add_distrib]

theorem TT_smul (a : ℂ) (c : s → ℂ) (x : Matrix (Fin n) (Fin n) ℝ) : TT s (a • c) x = a * TT s c x := by
  simp [TT, Finset.mul_sum, mul_assoc]

theorem TT_conj (c : s → ℂ) (x : Matrix (Fin n) (Fin n) ℝ) : TT s (fun m => conj (c m)) x = conj (TT s c x) := by
  simp [TT, map_sum, map_mul, Complex.conj_ofReal]

theorem TT_cont (c : s → ℂ) : Continuous fun κ : GL (Fin n) ℝ => TT s c κ.val := by
  unfold TT mo
  refine continuous_finsetSum _ fun m _ => continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  exact continuous_finsetProd _ fun p _ => (Units.continuous_val.matrix_elem p.1 p.2).pow _

def ch (m : MatrixExponent n) (τ : Fin n → ℝ) : ℝ := ∏ p : Fin n × Fin n, τ p.1 ^ m p

theorem mo_diagonal_mul (m : MatrixExponent n) (τ : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℝ) : mo m (diagonal τ * x) = ch m τ * mo m x := by
  simp only [mo, ch, diagonal_mul, mul_pow, Finset.prod_mul_distrib]

theorem TT_diag (c : s → ℂ) (τ : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℝ) :
    TT s c (diagonal τ * x) = TT s (fun m => (ch m.1 τ : ℂ) * c m) x := by
  simp only [TT, mo_diagonal_mul]
  exact Finset.sum_congr rfl fun m _ => by push_cast; ring
end

def sD (n d : ℕ) : Finset (MatrixExponent n) := (Finsupp.finite_of_degree_le (σ := Fin n × Fin n) d).toFinset

theorem supp_le {d : ℕ} (P : Pol n) (h : P.totalDegree ≤ d) : P.support ⊆ sD n d := fun m hm => by
  rw [sD, Set.Finite.mem_toFinset]
  show m.degree ≤ d
  exact (MvPolynomial.le_totalDegree hm).trans h

def sv (e : Fin n → Bool) (i : Fin n) : ℝ := if e i then -1 else 1
def su (e : Fin n → Bool) (i : Fin n) : ℝˣ := if e i then -1 else 1
def ke (e : Fin n → Bool) : GL (Fin n) ℝ := dg (su e)
def xr (e e' : Fin n → Bool) (i : Fin n) : Bool := xor (e i) (e' i)
def sg (ε : ℕ → ℕ) (e : Fin n → Bool) : ℂ := ∏ i : Fin n, (if e i then -1 else 1 : ℂ) ^ ε i

theorem coe_su_eq_sv (e : Fin n → Bool) (i : Fin n) : ((su e i : ℝˣ) : ℝ) = sv e i := by
  unfold su sv; split_ifs <;> simp

theorem ke_val_eq_diagonal (e : Fin n → Bool) : (ke e).val = diagonal (sv e) := by
  show (diagonal fun i => ((su e i : ℝˣ) : ℝ)) = _
  simp only [coe_su_eq_sv]

theorem tinv_ke_eq_self (e : Fin n → Bool) : transposeInverse₃ (ke e) = ke e := by
  apply Units.ext
  show (diagonal fun i => (((su e i)⁻¹ : ℝˣ) : ℝ))ᵀ = diagonal fun i => ((su e i : ℝˣ) : ℝ)
  rw [diagonal_transpose]
  congr 1; funext i
  unfold su; split_ifs <;> simp

theorem sv_xr_eq_mul (e e' : Fin n → Bool) : sv (xr e e') = fun i => sv e i * sv e' i := by
  funext i; unfold sv xr
  cases e i <;> cases e' i <;> simp

theorem diagonal_sv_mul_diagonal_sv (e e' : Fin n → Bool) : diagonal (sv e) * diagonal (sv e') = diagonal (sv (xr e e')) := by
  rw [diagonal_mul_diagonal, sv_xr_eq_mul]

theorem diag_sq (e : Fin n → Bool) (x : Matrix (Fin n) (Fin n) ℝ) : diagonal (sv e) * (diagonal (sv e) * x) = x := by
  have h : ∀ i, sv e i * sv e i = 1 := fun i => by unfold sv; split_ifs <;> simp
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
  simp only [h, diagonal_one, Matrix.one_mul]

theorem sg_xr_eq_mul (ε : ℕ → ℕ) (e e' : Fin n → Bool) : sg ε (xr e e') = sg ε e * sg ε e' := by
  unfold sg xr
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_pow]
  cases e i <;> cases e' i <;> simp

theorem sg_mul_self₆ (ε : ℕ → ℕ) (e : Fin n → Bool) : sg ε e * sg ε e = 1 := by
  rw [← sg_xr_eq_mul]
  unfold sg xr; simp

theorem involutive_xr (e : Fin n → Bool) : Function.Involutive (xr e) := fun e' => by
  funext i; unfold xr; cases e i <;> cases e' i <;> rfl

end GeneralLinearForms.GodementJacquet.OrthogonalReproducingKernel
