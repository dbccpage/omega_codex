import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Mathlib.LinearAlgebra.Lagrange
open Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
def CompleteHomogeneousEval {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) (k : ℕ) : ℂ := ∑ s : Sym ι k, (s.1.map y).prod
theorem hc_eq {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) (k : ℤ) :
    hc y k = if 0 ≤ k then CompleteHomogeneousEval y k.toNat else 0 := by
  simp [hc, CompleteHomogeneousEval, MvPolynomial.hsymm, ← Multiset.prod_hom']
theorem completeHomogeneous_zero₂ {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) : CompleteHomogeneousEval y 0 = 1 := by
  simp [CompleteHomogeneousEval, Sym.eq_nil_of_card_zero]
theorem completeHomogeneous_comp_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (y : κ → ℂ) (k) :
    CompleteHomogeneousEval (y ∘ e) k = CompleteHomogeneousEval y k :=
  Fintype.sum_equiv (Sym.equivCongr e) _ _ fun s => by simp
theorem completeHomogeneous_succ {N : ℕ} (y : Fin (N + 1) → ℂ) (k) :
    CompleteHomogeneousEval y (k + 1) = y 0 * CompleteHomogeneousEval y k + CompleteHomogeneousEval (fun i : Fin N => y i.succ) (k + 1) := by
  rw [← completeHomogeneous_comp_equiv (finSuccEquiv N).symm, ← completeHomogeneous_comp_equiv (finSuccEquiv N).symm y k, CompleteHomogeneousEval, CompleteHomogeneousEval, CompleteHomogeneousEval, mul_sum]
  refine ((symOptionSuccEquiv (α := Fin N) (n := k)).symm.sum_comp _).symm.trans ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun s _ => by
      change (Multiset.map _ (none ::ₘ s.1)).prod = _
      simp
  · exact sum_congr rfl fun s _ => by
      change (Multiset.map _ (Multiset.map _ s.1)).prod = _
      simp
def PP {N : ℕ} (y : Fin N → ℂ) (k : Fin N) : ℂ := ∏ l ∈ univ.erase k, (y k - y l)
def GG {N : ℕ} (y : Fin N → ℂ) (m : ℕ) : ℂ := ∑ k, y k ^ m / PP y k
theorem PP_ne_zero_of_injective {N : ℕ} {y : Fin N → ℂ} (h : Function.Injective y) (k) : PP y k ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hl => sub_ne_zero.2 fun e => ne_of_mem_erase hl (h e).symm
theorem GG_eq_ite_of_lt {N : ℕ} {y : Fin N → ℂ} (h : Function.Injective y) {m : ℕ} (hm : m < N) :
    GG y m = if m + 1 = N then 1 else 0 := by
  have := Lagrange.coeff_eq_sum (s := univ) h.injOn (P := Polynomial.X ^ m) (by simpa using hm)
  simp only [card_univ, Fintype.card_fin, Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [GG]; simp only [PP]; rw [← this]
  exact if_congr (by omega) rfl rfl
theorem GG_succ_recurrence {N : ℕ} {y : Fin (N + 1) → ℂ} (h : Function.Injective y) (m : ℕ) :
    GG y (m + 1) = y 0 * GG y m + GG (fun i => y i.succ) m := by
  have e : ∀ k : Fin N, PP y k.succ = (y k.succ - y 0) * PP (fun i => y i.succ) k := fun k => by
    rw [PP, PP, ← filter_ne', ← filter_ne', prod_filter, prod_filter, Fin.prod_univ_succ]
    simp [(Fin.succ_ne_zero k).symm]
  simp only [GG, Fin.sum_univ_succ, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  · ring
  refine sum_congr rfl fun k _ => ?_
  have h1 : y k.succ - y 0 ≠ 0 := sub_ne_zero.2 fun e => Fin.succ_ne_zero k (h e)
  have h2 := PP_ne_zero_of_injective (h.comp (Fin.succ_injective N)) k
  rw [e]; simp only [Function.comp_def] at h2; field_simp; ring
theorem completeHomogeneous_eq_GG (N : ℕ) : ∀ y : Fin N → ℂ, Function.Injective y → ∀ k m, m + 1 = N + k → CompleteHomogeneousEval y k = GG y m := by
  induction N with
  | zero =>
    intro y _ k m e
    obtain rfl : k = m + 1 := by omega
    simp [CompleteHomogeneousEval, GG]
  | succ N ih =>
    intro y h k
    induction k with
    | zero => intro m e; rw [completeHomogeneous_zero₂, GG_eq_ite_of_lt h (by omega), if_pos (by omega)]
    | succ k ik =>
      intro m e
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [completeHomogeneous_succ, GG_succ_recurrence h, ik m (by omega), ih (fun i => y i.succ) (h.comp (Fin.succ_injective N)) (k + 1) m (by omega)]
theorem completeHomogeneous_eq_of_injective {N : ℕ} {y : Fin N → ℂ} (h : Function.Injective y) (k : ℤ) (m : ℕ) (e : (m : ℤ) + 1 = N + k) :
    hc y k = GG y m := by
  rw [hc_eq]
  split_ifs with h0
  · exact completeHomogeneous_eq_GG N y h _ _ (by omega)
  · rw [GG_eq_ite_of_lt h (by omega), if_neg (by omega)]
def alt {n : ℕ} (e : Fin n → ℤ) (y : Fin n → ℂ) : ℂ := (Matrix.of fun i k => y k ^ e i).det
theorem lastEntry_le_of_antitone {n : ℕ} {μ : Fin n → ℤ} (h : Antitone μ) (i) : lastZ μ ≤ μ i := by
  have hn : n - 1 < n := by have := i.2; omega
  rw [lastZ, dotProduct, sum_eq_single ⟨n - 1, hn⟩]
  · rw [eA, if_pos (by simp; omega), one_mul]
    exact h (Fin.le_def.2 (by have := i.2; simp; omega))
  · intro b _ hb
    rw [eA, if_neg (fun e => hb (Fin.ext (by simp; omega))), zero_mul]
  · simp
theorem schur_alt0 {n : ℕ} {y : Fin n → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) :
    ∃ c, ∀ μ, Antitone μ → schur μ y = alt (fun i => μ i + (n - 1 - i)) y * c := by
  refine ⟨(Matrix.of fun k j : Fin n => y k ^ (j : ℕ) / PP y k).det, fun μ hμ => ?_⟩
  have e : (Matrix.of fun i j : Fin n => hc y (μ i - lastZ μ - i + j)) =
      (Matrix.of fun i k => (y k ^ lastZ μ)⁻¹ * (Matrix.of fun i k : Fin n => y k ^ (μ i + (n - 1 - i))) i k) *
        Matrix.of fun k j : Fin n => y k ^ (j : ℕ) / PP y k := by
    ext i j
    have := lastEntry_le_of_antitone hμ i
    have := i.2
    rw [of_apply, completeHomogeneous_eq_of_injective h _ (μ i - lastZ μ - i + j + n - 1).toNat (by omega), GG, mul_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [of_apply]
    rw [← mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ (h0 k), ← zpow_add₀ (h0 k)]
    congr 2; omega
  rw [schur, e, det_mul, det_mul_row, ← mul_assoc, ← mul_assoc, ← prod_zpow, ← prod_mul_distrib,
    prod_eq_one fun k _ => mul_inv_cancel₀ (zpow_ne_zero _ (h0 k)), one_mul]
  rfl
theorem schur_zero {n : ℕ} (y : Fin n → ℂ) : schur (fun _ => 0) y = 1 := by
  have : lastZ (fun _ : Fin n => 0) = 0 := by simp [lastZ, dotProduct]
  rw [schur, this, det_of_isUpperTriangular fun i j hij => by
    rw [of_apply, hc_eq, if_neg (by have : (j : ℕ) < i := hij; omega)]]
  simp [hc_eq, completeHomogeneous_zero₂]
theorem schur_alt {n : ℕ} {y : Fin n → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) :
    alt (fun i => (n : ℤ) - 1 - i) y ≠ 0 ∧ ∀ μ, Antitone μ →
      schur μ y * alt (fun i => (n : ℤ) - 1 - i) y = alt (fun i => μ i + (n - 1 - i)) y := by
  obtain ⟨c, hc⟩ := schur_alt0 h h0
  have := hc (fun _ => 0) antitone_const
  rw [schur_zero] at this
  simp only [zero_add] at this
  exact ⟨left_ne_zero_of_mul_eq_one this.symm, fun μ hμ => by
    rw [hc μ hμ, mul_assoc, mul_comm c, ← this, mul_one]⟩
theorem schur_cont {n : ℕ} (μ : Fin n → ℤ) {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) :
    ContinuousAt (schur μ) y := by
  refine ContinuousAt.mul (ContinuousAt.zpow₀ (Continuous.continuousAt (by fun_prop)) _
    (Or.inl (prod_ne_zero_iff.2 fun i _ => h0 i))) (Continuous.continuousAt ?_)
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [of_apply, hc]
  split_ifs
  · exact MvPolynomial.continuous_eval _
  · exact continuous_const
theorem generic {n : ℕ} {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) : ∃ u : ℂ → Fin n → ℂ,
    Filter.Tendsto u (nhdsWithin 0 {0}ᶜ) (nhds y) ∧
    ∀ᶠ t in nhdsWithin 0 {0}ᶜ, Function.Injective (u t) ∧ ∀ i, u t i ≠ 0 := by
  have tt : Filter.Tendsto (fun (t : ℂ) (i : Fin n) => y i + t * i) (nhdsWithin 0 {0}ᶜ) (nhds y) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ⟨_, tt, Filter.Eventually.and ?_ (Filter.eventually_all.2 fun i =>
    (tendsto_pi_nhds.1 tt i).eventually_ne (h0 i))⟩
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases e : y i = y j
  · filter_upwards [self_mem_nhdsWithin] with t ht h
    simp only [e, add_right_inj] at h
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ ht h)
  · filter_upwards [((tendsto_pi_nhds.1 tt i).sub (tendsto_pi_nhds.1 tt j)).eventually_ne (sub_ne_zero.2 e)]
      with t ht h
    exact absurd h (sub_ne_zero.1 ht)
end WhittakerFunctionals
