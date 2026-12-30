import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.PowerSumInjectivity
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.UnitPower

noncomputable section
open Polynomial Filter Topology
namespace PadicSections.G.PowerSums₂
open FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory
variable {l : ℕ} [Fact l.Prime]

theorem fac {b : PadicAlgClosure₃ l} (hb : ‖b‖ = 1) (n : ℕ) : Tendsto (fun N : ℕ => b ^ (N.factorial - n)) atTop (𝓝 (b⁻¹ ^ n)) := by
  have h0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 : Tendsto (fun N : ℕ => b ^ N.factorial) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨M, hM, h⟩ := FunctionFieldLFunctionRoots.exists_gt_forall_norm_pow_sub_one_le FunctionFieldLFunctionRoots.unitHasPowerNearOne_holds l {b} (by simpa using hb) (e / 2) (by positivity) 0
    refine ⟨M, fun N hN => ?_⟩
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hM hN
    rw [dist_eq_norm, hk, pow_mul]
    exact ((FunctionFieldLFunctionRoots.ultrametric_norm_pow_sub_one_le _ (by simp [hb]) k).trans (h b (by simp))).trans_lt (by linarith)
  have := h1.mul_const (b⁻¹ ^ n)
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [pow_sub₀ _ h0 (hN.trans N.self_le_factorial), inv_pow]

theorem tendsto_powerSum_factorial_sub (B : Multiset (PadicAlgClosure₃ l)) (hB : ∀ b ∈ B, ‖b‖ = 1) (n : ℕ) :
    Tendsto (fun N : ℕ => psm B (N.factorial - n)) atTop (𝓝 (psm (B.map (·⁻¹)) n)) := by
  simp only [psm, Multiset.map_map]
  exact tendsto_multiset_sum B fun b hb => fac (hB b hb) n

def HasRootPowerSums (P : (PadicAlgClosure₃ l)[X]) (a : ℕ → PadicAlgClosure₃ l) : Prop := P.eval 0 = 1 ∧ ∀ n, 1 ≤ n → psm P.roots n = a n

variable {P Q : (PadicAlgClosure₃ l)[X]} {a b : ℕ → PadicAlgClosure₃ l}
theorem HasRootPowerSums.ne (h : HasRootPowerSums P a) : P ≠ 0 := fun e => by simpa [e] using h.1
theorem HasRootPowerSums.congr (h : HasRootPowerSums P a) (e : ∀ n, 1 ≤ n → a n = b n) : HasRootPowerSums P b := ⟨h.1, fun n hn => (h.2 n hn).trans (e n hn)⟩
theorem HasRootPowerSums.one : HasRootPowerSums (1 : (PadicAlgClosure₃ l)[X]) fun _ => 0 := ⟨by simp, fun n _ => by simp [psm]⟩
theorem HasRootPowerSums.mul (h : HasRootPowerSums P a) (h' : HasRootPowerSums Q b) : HasRootPowerSums (P * Q) fun n => a n + b n :=
  ⟨by rw [eval_mul, h.1, h'.1, one_mul], fun n hn => by
    rw [roots_mul (mul_ne_zero h.ne h'.ne), psm, Multiset.map_add, Multiset.sum_add]
    exact congrArg₂ _ (h.2 n hn) (h'.2 n hn)⟩
theorem HasRootPowerSums.prod {ι : Type} (S : Finset ι) {P : ι → (PadicAlgClosure₃ l)[X]} {a : ι → ℕ → PadicAlgClosure₃ l} (h : ∀ i ∈ S, HasRootPowerSums (P i) (a i)) :
    HasRootPowerSums (∏ i ∈ S, P i) fun n => ∑ i ∈ S, a i n := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasRootPowerSums.one
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem HasRootPowerSums.iff (h : HasRootPowerSums P a) (h' : HasRootPowerSums Q b) : P = Q ↔ ∀ n, 1 ≤ n → a n = b n := by
  refine ⟨fun e n hn => by rw [← h.2 n hn, ← h'.2 n hn, e], fun e => ?_⟩
  have z : ∀ {P : (PadicAlgClosure₃ l)[X]} {a}, HasRootPowerSums P a → ∀ x ∈ P.roots, x ≠ 0 := fun h x hx e => by
    have := isRoot_of_mem_roots hx
    rw [e, IsRoot, h.1] at this; exact one_ne_zero this
  have hr : P.roots = Q.roots := FunctionFieldLFunctionRoots.multiset_eq_of_forall_powerSum_eq _ _ (z h) (z h') fun n hn =>
    ((h.2 n hn).trans (e n hn)).trans (h'.2 n hn).symm
  have e1 := (IsAlgClosed.splits P).eq_prod_roots
  have e2 := (IsAlgClosed.splits Q).eq_prod_roots
  rw [hr] at e1
  have a1 := congrArg (eval 0) e1
  have a2 := congrArg (eval 0) e2
  rw [h.1, eval_mul, eval_C] at a1
  rw [h'.1, eval_mul, eval_C] at a2
  have : P.leadingCoeff = Q.leadingCoeff := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one a1.symm) (a1.symm.trans a2)
  rw [this] at e1
  exact e1.trans e2.symm

theorem lin {x : PadicAlgClosure₃ l} (hx : x ≠ 0) {e : ℕ} (he : 1 ≤ e) :
    HasRootPowerSums (expand _ e (1 - C x * X)) fun n => if e ∣ n then (e : PadicAlgClosure₃ l) * x⁻¹ ^ (n / e) else 0 := by
  have : NeZero e := ⟨by omega⟩
  refine ⟨by simp [NeZero.ne e], fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgClosure₃ l) e
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ he
  have e1 : expand _ e (1 - C x * X) = C (-x) * (X ^ e - C x⁻¹) := by
    rw [mul_sub, ← C_mul]; simp [hx]; ring
  rw [e1, roots_C_mul _ (neg_ne_zero.2 hx), ← nthRoots, hz.nthRoots_eq hy, psm, Multiset.map_map]
  have e2 : ((Multiset.range e).map ((· ^ n) ∘ fun i => z ^ i * y)).sum = (∑ i ∈ Finset.range e, (z ^ n) ^ i) * y ^ n := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr (s₁ := Finset.range e) rfl fun i _ => by simp only [Function.comp]; ring
  rw [e2]
  show _ = if _ then _ else _
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ he, pow_mul, pow_mul, hz.pow_eq_one, hy]; simp
  · have := geom_sum_mul (z ^ n) e
    rw [← pow_mul, mul_comm n, pow_mul, hz.pow_eq_one, one_pow, sub_self] at this
    rw [(mul_eq_zero.1 this).resolve_right fun h' => h ((hz.pow_eq_one_iff_dvd n).1 (sub_eq_zero.1 h')), zero_mul]

theorem ex (Y : Multiset (PadicAlgClosure₃ l)) (hY : ∀ x ∈ Y, x ≠ 0) {e : ℕ} (he : 1 ≤ e) :
    HasRootPowerSums (expand _ e (pp Y)) fun n => if e ∣ n then e * psm (Y.map (·⁻¹)) (n / e) else 0 := by
  induction Y using Multiset.induction_on with
  | empty => simpa [pp, psm] using HasRootPowerSums.one
  | cons x Y ih =>
    rw [pp, Multiset.map_cons, Multiset.prod_cons, map_mul]
    refine ((lin (hY x (by simp)) he).mul (ih fun y hy => hY y (by simp [hy]))).congr fun n _ => ?_
    split_ifs <;> simp [psm, mul_add]

theorem ex1 (Y : Multiset (PadicAlgClosure₃ l)) (hY : ∀ x ∈ Y, x ≠ 0) : HasRootPowerSums (pp Y) (psm (Y.map (·⁻¹))) := by
  simpa using ex Y hY le_rfl

theorem dv (Y : Multiset (PadicAlgClosure₃ l)) (q : PadicAlgClosure₃ l) (n : ℕ) : psm ((Y.map (q / ·)).map (·⁻¹)) n = (q ^ n)⁻¹ * psm Y n := by
  simp only [psm, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 2; funext x; simp [div_eq_inv_mul, mul_pow, mul_comm]

theorem dv0 (Y : Multiset (PadicAlgClosure₃ l)) (hY : ∀ x ∈ Y, x ≠ 0) {q : PadicAlgClosure₃ l} (hq : q ≠ 0) : ∀ x ∈ Y.map (q / ·), x ≠ 0 := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  exact div_ne_zero hq (hY y hy)

end PadicSections.G.PowerSums₂
