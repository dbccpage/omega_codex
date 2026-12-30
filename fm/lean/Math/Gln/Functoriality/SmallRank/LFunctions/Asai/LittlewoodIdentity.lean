import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
variable {n : ℕ}
def VandermondeAlternant {n : ℕ} (y : Fin n → ℂ) : ℂ := alt (fun i => (n : ℤ) - 1 - i) y
theorem exp_rows (y : Fin (n + 1) → ℂ) (m : ℕ) (hm : m ≤ n) :
    ∑ k, y k ^ m * ((-1) ^ (k : ℕ) * VandermondeAlternant (fun l => y (k.succAbove l))) = if m = n then VandermondeAlternant y else 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i k => y k ^ (Fin.cons (m : ℤ) (fun i : Fin n => (n : ℤ) - 1 - i) : Fin (n + 1) → ℤ) i with hM
  have d : M.det = ∑ k, y k ^ m * ((-1) ^ (k : ℕ) * VandermondeAlternant (fun l => y (k.succAbove l))) := by
    rw [det_succ_row_zero]
    refine sum_congr rfl fun k _ => ?_
    have : M.submatrix Fin.succ k.succAbove = Matrix.of fun (i : Fin n) l => y (k.succAbove l) ^ ((n : ℤ) - 1 - i) := by
      ext i l; simp [hM]
    rw [this, VandermondeAlternant, alt]; simp [hM]; ring
  rw [← d]
  split_ifs with h
  · subst h
    rw [VandermondeAlternant, alt]; congr 1; ext i k
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hM]
    · simp [hM]
      congr 1; ring
  · have l : m < n := lt_of_le_of_ne hm h
    refine det_zero_of_row_eq (i := 0) (j := (⟨n - 1 - m, by omega⟩ : Fin n).succ) (Fin.succ_ne_zero _).symm ?_
    ext k
    simp only [hM, of_apply, Fin.cons_zero, Fin.cons_succ]
    congr 1
    push_cast [Nat.sub_sub]
    omega
theorem vandermonde_succAbove_mul_eq {y : Fin (n + 1) → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) (k : Fin (n + 1)) :
    (-1) ^ (k : ℕ) * VandermondeAlternant (fun l => y (k.succAbove l)) * PP y k = VandermondeAlternant y := by
  have nz : VandermondeAlternant y ≠ 0 := (schur_alt h h0).1
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i k => y k ^ (n - (i : ℕ)) with hA
  have dA : A.det ≠ 0 := by
    convert nz using 1
    rw [VandermondeAlternant, alt]; congr 1; ext i k
    have := i.2
    rw [hA, of_apply, of_apply, ← zpow_natCast]; congr 1; push_cast; omega
  let w : Fin (n + 1) → ℂ := fun k => (-1) ^ (k : ℕ) * VandermondeAlternant (fun l => y (k.succAbove l)) - VandermondeAlternant y / PP y k
  have z : A *ᵥ w = 0 := by
    ext i
    have := i.2
    have g := GG_eq_ite_of_lt h (m := n - (i : ℕ)) (by omega)
    have e : ∑ k, y k ^ (n - (i : ℕ)) * (VandermondeAlternant y / PP y k) = VandermondeAlternant y * (if n - (i : ℕ) + 1 = n + 1 then 1 else 0) := by
      rw [← g, GG, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [mulVec, dotProduct, hA, of_apply, w, mul_sub, sum_sub_distrib, Pi.zero_apply]
    rw [exp_rows y _ (by omega), e]
    by_cases c : n - (i : ℕ) = n
    · simp [c]
    · rw [if_neg c, if_neg (by omega)]; simp
  have := congrFun (eq_zero_of_mulVec_eq_zero dA z) k
  have hp := PP_ne_zero_of_injective h k
  simp only [w, Pi.zero_apply, sub_eq_zero] at this
  rw [this]; field_simp
theorem schur_branch {y : Fin (n + 1) → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) (ν : Dom n) :
    schur (ext (n + 1) ν.1) y =
      ∑ k, (-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k * schur ν.1 (fun l => y (k.succAbove l)) := by
  have hv := schur_alt h h0
  have a1 := hv.2 _ (ext_dom ν (n + 1)).1
  refine mul_right_cancel₀ hv.1 ?_
  rw [a1, alt, det_succ_row _ (Fin.last n), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have i' : Function.Injective (fun l => y (k.succAbove l)) := h.comp Fin.succAbove_right_injective
  have b := (schur_alt i' (fun l => h0 _)).2 ν.1 ν.2.1
  have sub : (Matrix.of fun i k => y k ^ (ext (n + 1) ν.1 i + (((n + 1 : ℕ) : ℤ) - 1 - (i : ℕ)))).submatrix (Fin.last n).succAbove k.succAbove =
      Matrix.of fun (i : Fin n) l => y (k.succAbove l) *
        (Matrix.of fun (i : Fin n) l => y (k.succAbove l) ^ (ν.1 i + ((n : ℤ) - 1 - (i : ℕ)))) i l := by
    ext i l
    have e : ext (n + 1) ν.1 i.castSucc = ν.1 i := by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
    simp only [submatrix_apply, of_apply, Fin.succAbove_last, e]
    rw [← zpow_one_add₀ (h0 _)]
    congr 1; push_cast; simp only [Fin.val_castSucc]; ring
  have e0 : ext (n + 1) ν.1 (Fin.last n) = 0 := by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
  have v := vandermonde_succAbove_mul_eq h h0 k
  have hp := PP_ne_zero_of_injective h k
  rw [sub, det_mul_row]
  simp only [of_apply, e0, Fin.val_last]
  change _ * _ * (_ * alt _ _) = _ * VandermondeAlternant y
  rw [← b, ← v]
  simp only [VandermondeAlternant]
  have : (0 : ℤ) + (((n + 1 : ℕ) : ℤ) - 1 - (n : ℕ)) = 0 := by push_cast; ring
  rw [this, zpow_zero, pow_add]
  field_simp
theorem schur_add_one {y : Fin n → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    schur (fun i => μ i + 1) y = (∏ i, y i) * schur μ y := by
  have hv := schur_alt h h0
  refine mul_right_cancel₀ hv.1 ?_
  rw [hv.2 _ (fun a b l => add_le_add_left (hμ l) 1), mul_assoc, hv.2 _ hμ, alt, alt, ← det_mul_row]
  congr 1; ext i k
  simp only [of_apply]
  rw [← zpow_one_add₀ (h0 _)]
  congr 1; ring
def PairDenominator {n : ℕ} (y : Fin n → ℂ) : ℂ := ∏ i, ∏ j ∈ Ioi i, (1 - y i * y j)
def DN {n : ℕ} (y : Fin n → ℂ) : ℂ := (∏ i, (1 - y i)) * PairDenominator y
theorem prod_Ioi (f : Fin n → ℂ) (i) : ∏ j ∈ Ioi i, f j = ∏ j, if i < j then f j else 1 := by
  rw [← Finset.filter_lt_eq_Ioi, prod_filter]
theorem pairDenominator_succ (y : Fin (n + 1) → ℂ) :
    PairDenominator y = (∏ j : Fin n, (1 - y 0 * y j.succ)) * PairDenominator (fun i => y i.succ) := by
  simp only [PairDenominator, prod_Ioi]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]; simp [Fin.succ_pos]
  · refine prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]; simp [Fin.succ_lt_succ_iff]
theorem pairDenominator_succAbove : ∀ (n : ℕ) (y : Fin (n + 1) → ℂ) (k : Fin (n + 1)),
    PairDenominator y = (∏ l, (1 - y k * y (k.succAbove l))) * PairDenominator (fun l => y (k.succAbove l)) := by
  intro n
  induction n with
  | zero =>
    intro y k
    obtain rfl : k = 0 := Fin.ext (by omega)
    simp [PairDenominator]
  | succ n ih =>
    intro y k
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using pairDenominator_succ y
    · rw [pairDenominator_succ y, ih (fun i => y i.succ) k, pairDenominator_succ (fun l => y (k.succ.succAbove l)),
        Fin.prod_univ_succ (fun l => 1 - y k.succ * y (k.succ.succAbove l)),
        Fin.prod_univ_succAbove (fun j => 1 - y 0 * y j.succ) k]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      ring
theorem littlewoodDenominator_succAbove (y : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    DN y = ((1 - y k) * ∏ l, (1 - y k * y (k.succAbove l))) * DN (fun l => y (k.succAbove l)) := by
  rw [DN, DN, pairDenominator_succAbove n y k, Fin.prod_univ_succAbove _ k]; ring
theorem prodDifferences_succ {N : ℕ} (y : Fin (N + 1) → ℂ) (k : Fin N) :
    PP y k.succ = (y k.succ - y 0) * PP (fun i => y i.succ) k := by
  rw [PP, PP, ← filter_ne', ← filter_ne', prod_filter, prod_filter, Fin.prod_univ_succ]
  simp [(Fin.succ_ne_zero k).symm]
theorem prodDifferences_zero {N : ℕ} (y : Fin (N + 1) → ℂ) : PP y 0 = ∏ i : Fin N, (y 0 - y i.succ) := by
  rw [PP, ← filter_ne', prod_filter, Fin.prod_univ_succ]; simp [Fin.succ_ne_zero]
theorem lag {y : Fin (n + 1) → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) (h1 : ∀ i, y i ≠ -1) :
    ∑ k, (-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k * ((1 - y k) * ∏ l, (1 - y k * y (k.succAbove l))) =
      1 - ∏ i, y i := by
  set w : Fin (n + 2) → ℂ := Fin.cons (-1) y with hw
  set z : Fin (n + 3) → ℂ := Fin.cons 0 w with hz
  have wi : Function.Injective w := Fin.cons_injective_iff.2 ⟨fun ⟨i, e⟩ => h1 i e, h⟩
  have zi : Function.Injective z := Fin.cons_injective_iff.2 ⟨fun ⟨i, e⟩ => by
    refine Fin.cases (fun e => ?_) (fun i e => ?_) i e
    · simp [hw] at e
    · simp [hw] at e; exact h0 i e, wi⟩
  set p : Polynomial ℂ := ∏ j, (1 - Polynomial.X * Polynomial.C (y j)) with hp
  have pd : p.natDegree ≤ n + 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
    compute_degree
  have pe : ∀ t, p.eval t = ∏ j, (1 - t * y j) := fun t => by
    simp only [hp, Polynomial.eval_prod]
    exact prod_congr rfl fun j _ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have key := Lagrange.coeff_eq_sum (s := univ) zi.injOn (P := p) (by
    simp only [card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le pd).trans_lt (by exact_mod_cast (by omega : n + 1 < n + 3)))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp; omega)] at key
  change 0 = ∑ i, p.eval (z i) / PP z i at key
  have e0 : PP z 0 = ∏ i, (- y i) := by
    rw [prodDifferences_zero, Fin.prod_univ_succ]; simp [hz, hw]
  have e1 : PP z (Fin.succ 0) = - ∏ i, (-1 - y i) := by
    rw [prodDifferences_succ, show (fun i => z i.succ) = w from funext fun i => by simp [hz], prodDifferences_zero, Fin.prod_univ_succ]
    simp [hz, hw]
    exact (Fin.prod_univ_succ (fun i => -1 - y i)).symm
  have e2 : ∀ k : Fin (n + 1), PP z k.succ.succ = y k * (y k + 1) * PP y k := fun k => by
    rw [prodDifferences_succ, show (fun i => z i.succ) = w from funext fun i => by simp [hz], prodDifferences_succ,
      show (fun i => w i.succ) = y from funext fun i => by simp [hw]]
    simp [hz, hw]; ring
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1] at key
  simp only [e2] at key
  have z0 : z 0 = 0 := by simp [hz]
  have z1 : z (Fin.succ 0) = -1 := by simp [hz, hw]
  have z2 : ∀ k : Fin (n + 1), z k.succ.succ = y k := fun k => by simp [hz, hw]
  simp only [z0, z1, z2, pe] at key
  have n1 : ∀ i, y i + 1 ≠ 0 := fun i e => h1 i (eq_neg_of_add_eq_zero_left e)
  have a1 : ∏ i, (- y i) = (-1) ^ (n + 1) * ∏ i, y i := by simp [Finset.prod_neg]
  have a2 : ∏ i, (-1 - y i) = (-1) ^ (n + 1) * ∏ j, (1 - -1 * y j) := by
    rw [show (-1 : ℂ) ^ (n + 1) = ∏ _i : Fin (n + 1), (-1 : ℂ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  set P := ∏ i, y i with hP
  set F := ∏ j, (1 - -1 * y j) with hF
  have P0 : P ≠ 0 := prod_ne_zero_iff.2 fun i _ => h0 i
  have F0 : F ≠ 0 := prod_ne_zero_iff.2 fun i _ => fun e => n1 i (by linear_combination e)
  have s2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have s0 : ((-1 : ℂ) ^ n) ≠ 0 := by simp
  set S := ∑ k : Fin (n + 1), (∏ j, (1 - y k * y j)) / (y k * (y k + 1) * PP y k) with hS
  have term : ∀ k, (-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k * ((1 - y k) * ∏ l, (1 - y k * y (k.succAbove l))) =
      (-1) ^ n * P * ((∏ j, (1 - y k * y j)) / (y k * (y k + 1) * PP y k)) := fun k => by
    have hp' := PP_ne_zero_of_injective h k
    have := h0 k
    have := n1 k
    rw [hP, Fin.prod_univ_succAbove _ k, Fin.prod_univ_succAbove (fun j => 1 - y k * y j) k]
    field_simp
    ring
  simp only [term]
  rw [← mul_sum, ← hS]
  rw [a1, a2, pow_succ] at key
  simp only [zero_mul, sub_zero, prod_const_one] at key
  field_simp at key
  linear_combination (-1 : ℂ) * key
end CMBaseChange
end
end
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
variable {n : ℕ}
theorem dom_inj : Function.Injective (fun (μ : Dom n) (i : Fin n) => (μ.1 i).toNat) := fun μ ν e =>
  Subtype.ext (funext fun i => by
    have := congrFun e i; have := μ.nonneg i; have := ν.nonneg i; simp only at *; omega)
theorem pi_sum {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    HasSum (fun l : Fin n → ℕ => ∏ i, q ^ l i) ((1 - q)⁻¹ ^ n) := by
  have s : ∀ _ : Fin n, Summable fun l : ℕ => ‖((q : ℝ) : ℂ) ^ l‖ := fun _ => by
    simpa [abs_of_nonneg q0] using summable_geometric_of_lt_one q0 q1
  obtain ⟨a, b⟩ := sum_pi n (fun _ l => ((q : ℝ) : ℂ) ^ l) s
  have c : ∀ l : Fin n → ℕ, ‖∏ k, ((q : ℝ) : ℂ) ^ l k‖ = ∏ k, q ^ l k := fun l => by
    simp only [norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg q0]
  simp only [c] at a
  refine a.hasSum_iff.2 ?_
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  rw [b, prod_const, tsum_geometric_of_norm_lt_one (by simpa [abs_of_nonneg q0] using q1)]
  simp
theorem exists_summable_bound_jacobiTrudi {y : Fin n → ℂ} (h1 : ‖y‖ < 1) : ∃ (d : ℝ) (b : Dom n → ℝ), 0 < d ∧ ‖y‖ + d < 1 ∧ Summable b ∧
    ∀ (μ : Dom n) (z : Fin n → ℂ), ‖z‖ ≤ ‖y‖ + d → ‖JT μ.1 z‖ ≤ b μ := by
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - ‖y‖) / 3 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith
  obtain ⟨C, C0, hC⟩ := norm_JT_le_mul_prod_pow n n (r := ‖y‖ + d) (r' := ‖y‖ + 2 * d) (by positivity) (by linarith)
  have q1 : ‖y‖ + 2 * d < 1 := by rw [hd]; linarith
  exact ⟨d, fun μ => C * ∏ i, (‖y‖ + 2 * d) ^ (μ.1 i).toNat, d0, by linarith,
    ((pi_sum (n := n) (by positivity) q1).summable.comp_injective dom_inj).mul_left C, fun μ z hz => hC μ z hz⟩
theorem littlewoodDenominator_ne_zero {y : Fin n → ℂ} (h1 : ∀ i, ‖y i‖ < 1) : DN y ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => one_sub_ne (h1 i)) (prod_ne_zero_iff.2 fun i _ =>
    prod_ne_zero_iff.2 fun j _ => one_sub_ne (by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1 i) (h1 j).le))
def shiftD (μ : Dom n) : Dom n := ⟨fun i => μ.1 i + 1, fun a b l => by have := μ.2.1 l; simp only; omega,
  lastZ_nonneg fun i => by have := μ.nonneg i; omega⟩
def dominantExtendZero (ν : Dom n) : Dom (n + 1) := ⟨ext (n + 1) ν.1, (ext_dom ν _).1, lastZ_nonneg (ext_dom ν _).2⟩
theorem ext_last (ν : Fin n → ℤ) : ext (n + 1) ν (Fin.last n) = 0 := by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
theorem ext_cast (ν : Fin n → ℤ) (i : Fin n) : ext (n + 1) ν i.castSucc = ν i := by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
theorem split_bij : Function.Bijective (Sum.elim shiftD dominantExtendZero : Dom (n + 1) ⊕ Dom n → Dom (n + 1)) := by
  constructor
  · rintro (a | a) (b | b) e
    · simp only [Sum.elim_inl] at e
      congr 1
      exact Subtype.ext (funext fun i => by
        have := congrFun (congrArg Subtype.val e) i; simp only [shiftD] at this; omega)
    · have := congrFun (congrArg Subtype.val e) (Fin.last n)
      simp only [Sum.elim_inl, Sum.elim_inr, shiftD, dominantExtendZero, ext_last] at this
      have := a.nonneg (Fin.last n); omega
    · have := congrFun (congrArg Subtype.val e) (Fin.last n)
      simp only [Sum.elim_inl, Sum.elim_inr, shiftD, dominantExtendZero, ext_last] at this
      have := b.nonneg (Fin.last n); omega
    · simp only [Sum.elim_inr] at e
      congr 1
      exact Subtype.ext (funext fun i => by
        have := congrFun (congrArg Subtype.val e) i.castSucc; simpa only [dominantExtendZero, ext_cast] using this)
  · intro μ
    by_cases c : μ.1 (Fin.last n) = 0
    · refine ⟨.inr ⟨fun i => μ.1 i.castSucc, fun a b l => μ.2.1 (Fin.castSucc_le_castSucc_iff.2 l),
        lastZ_nonneg fun i => μ.nonneg _⟩, Subtype.ext (funext fun i => ?_)⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [dominantExtendZero, ext_last, c]
      · simp [dominantExtendZero, ext_cast]
    · have p : ∀ i, 1 ≤ μ.1 i := fun i => by
        have := μ.2.1 (Fin.le_last i); have := μ.nonneg (Fin.last n); omega
      refine ⟨.inl ⟨fun i => μ.1 i - 1, fun a b l => by have := μ.2.1 l; simp only; omega,
        lastZ_nonneg fun i => by have := p i; omega⟩, Subtype.ext (funext fun i => ?_)⟩
      simp [shiftD]
theorem split_sum (f : Dom (n + 1) → ℂ) {a b : ℂ} (ha : HasSum (f ∘ shiftD) a) (hb : HasSum (f ∘ dominantExtendZero) b) :
    HasSum f (a + b) := by
  have h : HasSum (f ∘ Sum.elim shiftD dominantExtendZero) (a + b) := HasSum.sum (f := f ∘ Sum.elim shiftD dominantExtendZero) ha hb
  exact (Equiv.ofBijective _ split_bij).hasSum_iff.1 h
theorem littlewood_hasSum_schur_of_injective : ∀ (n : ℕ) (y : Fin n → ℂ), Function.Injective y → (∀ i, y i ≠ 0) → (∀ i, ‖y i‖ < 1) →
    HasSum (fun μ : Dom n => schur μ.1 y) (DN y)⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro y _ _ _
    let u : Dom 0 := ⟨fun _ => 0, antitone_const, by simp [lastZ, dotProduct]⟩
    have hu : ∀ μ : Dom 0, μ = u := fun μ => Subtype.ext (funext fun i => i.elim0)
    have := hasSum_single (f := fun μ : Dom 0 => schur μ.1 y) u (fun b hb => absurd (hu b) hb)
    simpa [DN, PairDenominator, u, schur_zero] using this
  | succ n ih =>
    intro y hi h0 h1
    obtain ⟨d, b, _, _, su, bd⟩ := exists_summable_bound_jacobiTrudi ((pi_norm_lt_iff one_pos).2 h1)
    have hf : Summable fun μ : Dom (n + 1) => schur μ.1 y := .of_norm_bounded su fun μ => by
      rw [schur_eq_jacobiTrudi μ.2.1 (Dom.nonneg μ) h0]; exact bd μ y (by linarith)
    obtain ⟨T, hT⟩ := hf
    obtain ⟨P, hP⟩ : ∃ P, P = ∏ i, y i := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1) → ℂ, w = fun k => (-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = ∑ k, w k * (DN fun l => y (k.succAbove l))⁻¹ := ⟨_, rfl⟩
    have ha : HasSum ((fun μ : Dom (n + 1) => schur μ.1 y) ∘ shiftD) (P * T) :=
      hs_congr (hT.mul_left P) (fun μ => by rw [hP]; exact schur_add_one hi h0 μ.2.1) rfl
    have hb : HasSum ((fun μ : Dom (n + 1) => schur μ.1 y) ∘ dominantExtendZero) B :=
      hs_congr (hasSum_sum fun k _ => (ih _ (hi.comp Fin.succAbove_right_injective) (fun _ => h0 _)
        (fun _ => h1 _)).mul_left (w k)) (fun ν => by rw [hw]; exact schur_branch hi h0 ν) hB
    have e1 : T = P * T + B := hT.unique (split_sum _ ha hb)
    have d0 := littlewoodDenominator_ne_zero h1
    have e2 : B * DN y = 1 - P := by
      rw [hP, ← lag hi h0 fun i e => by have := h1 i; simp [e] at this, hB, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      have d1 : (DN fun l => y (k.succAbove l)) ≠ 0 := littlewoodDenominator_ne_zero fun _ => h1 _
      rw [littlewoodDenominator_succAbove y k, hw]; field_simp
    have p1 : 1 - P ≠ 0 := one_sub_ne (by
      rw [hP, norm_prod, Fin.prod_univ_succ]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1 0)
        (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (h1 _).le))
    have e3 : T = (DN y)⁻¹ := by
      have : (1 - P) * (T * DN y - 1) = 0 := by linear_combination (DN y) * e1 + e2
      have := (mul_eq_zero.1 this).resolve_left p1
      field_simp
      linear_combination this
    rwa [← e3]
theorem littlewood_hasSum_JT {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) (h1 : ∀ i, ‖y i‖ < 1) :
    HasSum (fun μ : Dom n => JT μ.1 y) (DN y)⁻¹ := by
  have hy : ‖y‖ < 1 := (pi_norm_lt_iff one_pos).2 h1
  obtain ⟨d, b, d0, d1, su, bd⟩ := exists_summable_bound_jacobiTrudi hy
  have nb : {z : Fin n → ℂ | ‖z‖ ≤ ‖y‖ + d} ∈ 𝓝 y :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_of_pos_right _ d0))
  have c1 := (continuousOn_tsum (s := {z | ‖z‖ ≤ ‖y‖ + d})
    (fun μ : Dom n => (continuous_JT μ.1).continuousOn) su (fun μ z hz => bd μ z hz)).continuousAt nb
  have sm : Summable fun μ : Dom n => JT μ.1 y := .of_norm_bounded su fun μ => bd μ y (by linarith)
  have c2 : ContinuousAt (fun y : Fin n → ℂ => (DN y)⁻¹) y :=
    ContinuousAt.inv₀ (Continuous.continuousAt (by unfold DN PairDenominator; fun_prop)) (littlewoodDenominator_ne_zero h1)
  obtain ⟨u, tt, g⟩ := generic h0
  rw [← tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp tt) (c2.tendsto.comp tt) ?_]
  · exact sm.hasSum
  filter_upwards [tt.eventually nb, g] with x u1 u2
  refine (hs_congr (littlewood_hasSum_schur_of_injective n _ u2.1 u2.2 fun i => ?_) (fun μ => (schur_eq_jacobiTrudi μ.2.1 (Dom.nonneg μ) u2.2).symm) rfl).tsum_eq
  exact ((norm_le_pi_norm _ i).trans u1).trans_lt d1
theorem littlewood_identity {α : Fin n → ℂ} {X : ℂ} (a0 : ∀ i, α i ≠ 0) (hX : X ≠ 0) (y1 : ∀ i, ‖X * α i‖ < 1) :
    HasSum (fun μ : Dom n => schur μ.1 α * X ^ ∑ i, μ.1 i)
      ((∏ i, (1 - α i * X)) * ∏ i, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * X ^ 2))⁻¹ := by
  have y0 : ∀ i, X * α i ≠ 0 := fun i => mul_ne_zero hX (a0 i)
  refine hs_congr (littlewood_hasSum_JT y0 y1) (fun μ => ?_) ?_
  · rw [← schur_eq_jacobiTrudi μ.2.1 (Dom.nonneg μ) y0, (inSchurDual n μ.1 α μ.2.1 a0).2 X hX]; ring
  · rw [DN, PairDenominator]
    congr 2
    · exact prod_congr rfl fun i _ => by ring
    · exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
theorem zpow_sum_eq_prod_pow_toNat {r : ℝ} (μ : Dom n) : r ^ ∑ i, μ.1 i = ∏ i, r ^ (μ.1 i).toNat := by
  have e : ∑ i, μ.1 i = ((∑ i, (μ.1 i).toNat : ℕ) : ℤ) := by
    push_cast; exact sum_congr rfl fun i _ => (Int.toNat_of_nonneg (Dom.nonneg μ i)).symm
  rw [e, zpow_natCast, prod_pow_eq_pow_sum]
theorem dom_geo {r : ℝ} (r0 : 0 ≤ r) (q1 : r < 1) : ∃ B ≤ (1 - r)⁻¹ ^ n, HasSum (fun μ : Dom n => r ^ ∑ i, μ.1 i) B := by
  have p := pi_sum (n := n) r0 q1
  obtain ⟨e, he⟩ : ∃ e : Dom n → Fin n → ℕ, e = fun μ i => (μ.1 i).toNat := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℕ) → ℝ, g = fun l => ∏ i, r ^ l i := ⟨_, rfl⟩
  have ei : Function.Injective e := he ▸ dom_inj
  rw [← hg] at p
  have sG : Summable fun μ => g (e μ) := p.summable.comp_injective ei
  have gn : ∀ l, 0 ≤ g l := fun l => hg ▸ prod_nonneg fun _ _ => pow_nonneg r0 _
  have tG := sG.tsum_le_tsum_of_inj e ei (fun c _ => gn c) (fun _ => le_rfl) p.summable
  rw [p.tsum_eq] at tG
  refine ⟨_, tG, ?_⟩
  have : (fun μ : Dom n => r ^ ∑ i, μ.1 i) = fun μ => g (e μ) := funext fun μ => by rw [hg, he]; exact zpow_sum_eq_prod_pow_toNat μ
  rw [this]; exact sG.hasSum
theorem littlewood_hasSum_norm_schur_le {α : Fin n → ℂ} {R r : ℝ} (a0 : ∀ i, α i ≠ 0) (a1 : ∀ i, ‖α i‖ ≤ R) (hR : 1 ≤ R) (r0 : 0 < r)
    (hr : R ^ 2 * r < 1) : ∃ S ≤ (1 - R ^ 2 * r)⁻¹ ^ (n * n),
      HasSum (fun μ : Dom n => ‖schur μ.1 α‖ * r ^ ∑ i, μ.1 i) S := by
  have rr : r ≤ R ^ 2 * r := le_mul_of_one_le_left r0.le (by nlinarith)
  obtain ⟨S, s1, s2⟩ := sq_sum a0 a1 r0 hr
  have q1 : r < 1 := rr.trans_lt hr
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - R ^ 2 * r)⁻¹ := ⟨_, rfl⟩
  have c1 : 1 ≤ c := hc ▸ (one_le_inv₀ (sub_pos.2 hr)).2 (sub_le_self _ (by positivity))
  obtain ⟨B, b1, b2⟩ := dom_geo (n := n) r0.le q1
  have u := (s2.add b2).div_const 2
  have bd : ∀ μ : Dom n, ‖schur μ.1 α‖ * r ^ ∑ i, μ.1 i ≤
      (‖schur μ.1 α‖ ^ 2 * r ^ ∑ i, μ.1 i + r ^ ∑ i, μ.1 i) / 2 := fun μ => by
    have := mul_nonneg (sq_nonneg (‖schur μ.1 α‖ - 1)) (zpow_pos r0 (∑ i, μ.1 i)).le
    linarith
  have w := u.summable.of_nonneg_of_le (fun μ => mul_nonneg (norm_nonneg _) (zpow_pos r0 _).le) bd
  refine ⟨_, (hasSum_le bd w.hasSum u).trans ?_, w.hasSum⟩
  have g1 : (1 - r)⁻¹ ≤ c := hc ▸ inv_anti₀ (sub_pos.2 hr) (by linarith)
  have g2 : (1 - r)⁻¹ ^ n ≤ c ^ (n * n) :=
    (pow_le_pow_left₀ (inv_nonneg.2 (sub_pos.2 q1).le) g1 n).trans (pow_le_pow_right₀ c1 (Nat.le_mul_self n))
  rw [← hc] at s1 ⊢
  linarith
theorem lit : LittlewoodIdentityStatement := fun n α X R ha hX hR hr => by
  have r0 : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have r1 : R * ‖X‖ < 1 := (mul_le_mul_of_nonneg_right hR2 r0.le).trans_lt hr
  refine ⟨littlewood_identity (fun i => (ha i).1) hX fun i => ?_, littlewood_hasSum_norm_schur_le (fun i => (ha i).1) (fun i => (ha i).2) hR r0 hr⟩
  rw [norm_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right (ha i).2 r0.le).trans_lt r1
end CMBaseChange
end
end
