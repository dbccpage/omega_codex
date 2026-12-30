import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NoncommRing
section
open PowerSeries
noncomputable section
namespace TwistedTraceFormula.S
def ppP (L : Multiset ℂ) (s : ℂ) : PowerSeries ℂ := (L.map fun l => 1 - C (l + s) * X).prod
def PerelomovPopovInjective : Prop := ∀ (L M : Multiset ℂ) (γ : ℕ → ℂ), Multiset.card L = Multiset.card M →
  (1 - X * PowerSeries.mk γ) * ppP L 0 = ppP L 1 → (1 - X * PowerSeries.mk γ) * ppP M 0 = ppP M 1 → L = M
end TwistedTraceFormula.S
end
end
section
noncomputable section
namespace TwistedTraceFormula.S
namespace PP

def q (A : Multiset ℂ) : Polynomial ℂ :=
  (A.map fun a => 1 - Polynomial.C a * Polynomial.X).prod

theorem q_zero : q 0 = 1 := by simp [q]

theorem q_cons (a : ℂ) (A : Multiset ℂ) :
    q (a ::ₘ A) = (1 - Polynomial.C a * Polynomial.X) * q A := by simp [q]

theorem q_add (A B : Multiset ℂ) : q (A + B) = q A * q B := by simp [q]

theorem natDegree_q (A : Multiset ℂ) : (q A).natDegree ≤ Multiset.card A := by
  induction A using Multiset.induction_on with
  | empty => simp [q_zero]
  | cons a A ih =>
    rw [q_cons, Multiset.card_cons, add_comm]
    refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ih)
    compute_degree

theorem reflect_q (A : Multiset ℂ) :
    Polynomial.reflect (Multiset.card A) (q A)
      = (A.map fun a => Polynomial.X - Polynomial.C a).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [q_zero, Polynomial.reflect_one]
  | cons a A ih =>
    have h1 : (1 - Polynomial.C a * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by compute_degree
    rw [q_cons, Multiset.card_cons, add_comm, Polynomial.reflect_mul _ _ h1 (natDegree_q A), ih,
      Polynomial.reflect_sub, Polynomial.reflect_one, Polynomial.reflect_C_mul,
      Polynomial.reflect_one_X]
    simp

theorem q_inj {A B : Multiset ℂ} (hc : Multiset.card A = Multiset.card B) (h : q A = q B) :
    A = B := by
  have h2 := reflect_q A
  rw [hc, h, reflect_q B] at h2
  have h3 := congrArg Polynomial.roots h2
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C,
    eq_comm] at h3

theorem coe_q (A : Multiset ℂ) : ((q A : Polynomial ℂ) : PowerSeries ℂ) = ppP A 0 := by
  induction A using Multiset.induction_on with
  | empty => simp [q_zero, ppP]
  | cons a A ih =>
    have : ppP (a ::ₘ A) 0 = (1 - PowerSeries.C a * PowerSeries.X) * ppP A 0 := by simp [ppP]
    rw [this, ← ih, q_cons, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]

theorem ppP_one_eq_ppP_map_add_one (A : Multiset ℂ) : ppP A 1 = ppP (A.map (· + 1)) 0 := by
  simp [ppP, Multiset.map_map]

theorem eq_of_shift {L M : Multiset ℂ}
    (h : L.map (· + 1) + M = M.map (· + 1) + L) : L = M := by
  have inj : Function.Injective (fun z : ℂ => z + 1) := add_left_injective 1
  have step : ∀ c : ℂ, (Multiset.count c L : ℤ) - Multiset.count c M
      = (Multiset.count (c + 1) L : ℤ) - Multiset.count (c + 1) M := by
    intro c
    have h1 := congrArg (Multiset.count (c + 1)) h
    rw [Multiset.count_add, Multiset.count_add,
      Multiset.count_map_eq_count' (fun z : ℂ => z + 1) L inj c,
      Multiset.count_map_eq_count' (fun z : ℂ => z + 1) M inj c] at h1
    omega
  have per : ∀ (c : ℂ) (n : ℕ), (Multiset.count c L : ℤ) - Multiset.count c M
      = (Multiset.count (c + n) L : ℤ) - Multiset.count (c + n) M := by
    intro c n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, step (c + n)]
      simp [add_assoc]
  ext c
  by_contra hne
  have hmem : ∀ n : ℕ, c + n ∈ ((L + M).toFinset : Set ℂ) := by
    intro n
    have h0 : (Multiset.count (c + n) L : ℤ) - Multiset.count (c + n) M ≠ 0 := by
      rw [← per c n]
      omega
    have h1 : 0 < Multiset.count (c + n) (L + M) := by
      rw [Multiset.count_add]
      omega
    simpa using Multiset.count_pos.mp h1
  have hinj : Function.Injective (fun n : ℕ => c + (n : ℂ)) := fun a b hab => by
    simpa using hab
  exact Set.infinite_of_injective_forall_mem hinj hmem (Finset.finite_toSet _)

end PP

theorem perelomovPopovInjective₂ : PerelomovPopovInjective := by
  intro L M γ hc hL hM
  apply PP.eq_of_shift
  apply PP.q_inj (by simp [hc, add_comm])
  apply Polynomial.coe_injective
  rw [PP.q_add, PP.q_add, Polynomial.coe_mul, Polynomial.coe_mul, PP.coe_q, PP.coe_q, PP.coe_q,
    PP.coe_q, ← PP.ppP_one_eq_ppP_map_add_one, ← PP.ppP_one_eq_ppP_map_add_one, ← hL, ← hM]
  ring

end TwistedTraceFormula.S
end
end
section
open Finset
noncomputable section
namespace TwistedTraceFormula.S.MatrixPowerCommutators
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
def pwL (E : ι → ι → Module.End ℂ V) : ℕ → ι → ι → Module.End ℂ V
  | 0, a, b => if a = b then 1 else 0
  | m + 1, a, b => ∑ c, E a c * pwL E m c b
def Comm (E : ι → ι → Module.End ℂ V) : Prop := ∀ a b c d,
  E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)
theorem commutator_pwL {E : ι → ι → Module.End ℂ V} (hc : Comm E) (m : ℕ) (i j k l : ι) :
    E i j * pwL E m k l - pwL E m k l * E i j =
      (if j = k then pwL E m i l else 0) - (if i = l then pwL E m k j else 0) := by
  induction m generalizing k l with
  | zero =>
    simp only [pwL]
    split_ifs <;> subst_vars <;> simp_all
  | succ m ih =>
    have step : ∀ c, E i j * (E k c * pwL E m c l) - E k c * pwL E m c l * E i j =
        (if j = k then E i c * pwL E m c l else 0) - (if c = i then E k j * pwL E m c l else 0) +
        ((if j = c then E k c * pwL E m i l else 0) - (if i = l then E k c * pwL E m c j else 0)) := by
      intro c
      have e1 : E i j * (E k c * pwL E m c l) - E k c * pwL E m c l * E i j =
        (E i j * E k c - E k c * E i j) * pwL E m c l + E k c * (E i j * pwL E m c l - pwL E m c l * E i j) := by
        noncomm_ring
      rw [e1, hc, ih]
      split_ifs <;> noncomm_ring
    rw [pwL, pwL, pwL, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [step, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    abel
variable {E : ι → ι → Module.End ℂ V} {κ : Type*} [LinearOrder κ] {blk : ι → κ} {K : Submodule ℂ V}
theorem comm_apply (hc : Comm E) (m : ℕ) (a c b : ι) (v : V) : E a c (pwL E m c b v) =
    pwL E m c b (E a c v) + pwL E m a b v - (if a = b then pwL E m c c v else 0) := by
  have h := congrArg (fun T : Module.End ℂ V => T v) (commutator_pwL hc m a c c b)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]; split_ifs <;> (try simp only [LinearMap.zero_apply, sub_zero]) <;> abel
theorem low (hc : Comm E) (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K)
    (hN : ∀ a b, blk a < blk b → ∀ v, E a b v ∈ K) (m : ℕ) :
    ∀ a b, blk a < blk b → ∀ v, pwL E m a b v ∈ K := by
  induction m with
  | zero =>
    intro a b h v
    have : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
    simp [pwL, this]
  | succ m ih =>
    intro a b h v
    rw [pwL, LinearMap.sum_apply]
    refine K.sum_mem fun c _ => ?_
    rw [Module.End.mul_apply]
    rcases lt_trichotomy (blk a) (blk c) with h1 | h1 | h1
    · exact hN a c h1 _
    · exact hK a c h1 _ (ih c b (h1 ▸ h) v)
    · have hab : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      rw [comm_apply hc, if_neg hab, sub_zero]
      exact K.add_mem (ih c b (h1.trans h) _) (ih a b h v)
theorem diag_rec (hc : Comm E) (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K)
    (hN : ∀ a b, blk a < blk b → ∀ v, E a b v ∈ K) (m : ℕ) (a b : ι) (hab : blk a = blk b) (v : V) :
    K.mkQ (pwL E (m + 1) a b v) = ∑ c ∈ univ.filter (fun c => blk c = blk a), K.mkQ (E a c (pwL E m c b v)) +
      ((univ.filter fun c => blk c < blk a).card : ℂ) • K.mkQ (pwL E m a b v) -
      (if a = b then ∑ c ∈ univ.filter (fun c => blk c < blk a), K.mkQ (pwL E m c c v) else 0) := by
  have z : ∀ w ∈ K, K.mkQ w = 0 := fun w hw => by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hw
  have key : ∀ c, K.mkQ ((E a c * pwL E m c b) v) = (if blk c = blk a then K.mkQ (E a c (pwL E m c b v)) else 0) +
      (if blk c < blk a then K.mkQ (pwL E m a b v) - (if a = b then K.mkQ (pwL E m c c v) else 0) else 0) := by
    intro c
    rw [Module.End.mul_apply]
    rcases lt_trichotomy (blk a) (blk c) with h1 | h1 | h1
    · rw [if_neg (ne_of_gt h1), if_neg (not_lt.2 h1.le), z _ (hN a c h1 _), add_zero]
    · rw [if_pos h1.symm, if_neg (by rw [h1]; exact lt_irrefl _), add_zero]
    · rw [if_neg (ne_of_lt h1), if_pos h1, zero_add, comm_apply hc, map_sub, map_add,
        z _ (low hc hK hN m c b (hab ▸ h1) _), zero_add]
      split_ifs <;> simp
  rw [pwL, LinearMap.sum_apply, map_sum]
  simp only [key, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  by_cases hb : a = b
  · simp only [hb, if_true]; abel
  · simp only [hb, if_false, Finset.sum_const_zero, sub_zero]
end TwistedTraceFormula.S.MatrixPowerCommutators
end
end
section
open Finset
noncomputable section
namespace TwistedTraceFormula.S.MatrixPowerCommutators
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → ι → Module.End ℂ V} {κ : Type*} [LinearOrder κ] {blk : ι → κ} {K : Submodule ℂ V}
def ShiftedBlockOperator (E : ι → ι → Module.End ℂ V) (blk : ι → κ) (i : κ) (N : ℂ) (a c : ι) : Module.End ℂ V :=
  if blk a = i ∧ blk c = i then E a c + (if a = c then N • 1 else 0) else 0
def IndicesBeforeBlock (blk : ι → κ) (i : κ) : ℕ := (univ.filter fun c => blk c < i).card
def ud (E : ι → ι → Module.End ℂ V) (blk : ι → κ) (i : κ) (h : V) : ℕ → V
  | 0 => h
  | k + 1 => -∑ c ∈ univ.filter (fun c => blk c < i), pwL E k c c h
theorem pwL_Eb_mem (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K) (i : κ) (N : ℂ) (t : ℕ) :
    ∀ a b, ∀ u ∈ K, pwL (ShiftedBlockOperator E blk i N) t a b u ∈ K := by
  induction t with
  | zero => intro a b u hu; simp only [pwL]; split_ifs <;> simp [hu]
  | succ t ih =>
    intro a b u hu
    rw [pwL, LinearMap.sum_apply]
    refine K.sum_mem fun c _ => ?_
    rw [Module.End.mul_apply, ShiftedBlockOperator]
    have hv := ih c b u hu
    split_ifs with h1 h2
    · rw [LinearMap.add_apply]
      refine K.add_mem (hK a c (h1.1.trans h1.2.symm) _ hv) ?_
      rw [LinearMap.smul_apply, Module.End.one_apply]
      exact K.smul_mem _ hv
    · rw [add_zero]; exact hK a c (h1.1.trans h1.2.symm) _ hv
    · simp
theorem mkQ_resp (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K) {a c : ι} (h : blk a = blk c) {x y : V}
    (e : K.mkQ x = K.mkQ y) : K.mkQ (E a c x) = K.mkQ (E a c y) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at *
  rw [← map_sub]; exact hK a c h _ e
variable (E blk K) in
theorem mkQ_matrixPower_block_recursion (hc : Comm E) (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K)
    (hN : ∀ a b, blk a < blk b → ∀ v, E a b v ∈ K) (h : V) (i : κ) (m : ℕ) : ∀ a b, blk a = i → blk b = i →
    K.mkQ (pwL E m a b h) =
      ∑ k ∈ range (m + 1), K.mkQ (pwL (ShiftedBlockOperator E blk i (IndicesBeforeBlock blk i)) (m - k) a b (ud E blk i h k)) := by
  induction m with
  | zero => intro a b _ _; simp [pwL, ud]
  | succ m ih =>
    intro a b ha hb
    set Q := pwL (ShiftedBlockOperator E blk i (IndicesBeforeBlock blk i))
    rw [Finset.sum_range_succ, Nat.sub_self]
    have e1 : ∀ k ∈ range (m + 1), K.mkQ (Q (m + 1 - k) a b (ud E blk i h k)) =
        ∑ c, K.mkQ (ShiftedBlockOperator E blk i (IndicesBeforeBlock blk i) a c (Q (m - k) c b (ud E blk i h k))) := by
      intro k hk
      rw [show m + 1 - k = (m - k) + 1 by have := Finset.mem_range.1 hk; omega]
      simp only [Q, pwL, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    have e2 : ∀ c, ∑ k ∈ range (m + 1), K.mkQ (ShiftedBlockOperator E blk i (IndicesBeforeBlock blk i) a c (Q (m - k) c b (ud E blk i h k))) =
        if blk c = i then K.mkQ (E a c (pwL E m c b h)) +
          (if a = c then (IndicesBeforeBlock blk i : ℂ) • K.mkQ (pwL E m c b h) else 0) else 0 := by
      intro c
      rw [← map_sum, ← map_sum]
      by_cases hc : blk c = i
      · have hX : K.mkQ (∑ k ∈ range (m + 1), Q (m - k) c b (ud E blk i h k)) = K.mkQ (pwL E m c b h) := by
          rw [map_sum, ih c b hc hb]
        rw [if_pos hc, ShiftedBlockOperator, if_pos ⟨ha, hc⟩, LinearMap.add_apply, map_add, mkQ_resp hK (ha.trans hc.symm) hX]
        split_ifs with hac
        · rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, hX]
        · simp
      · rw [if_neg hc, ShiftedBlockOperator, if_neg (fun h' => hc h'.2)]; simp
    rw [Finset.sum_congr rfl fun c _ => e2 c, diag_rec hc hK hN m a b (ha.trans hb.symm) h]
    subst ha
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
    have hs : ∑ x ∈ (univ.filter fun c => blk c = blk a).filter (fun x => a = x),
        (IndicesBeforeBlock blk (blk a) : ℂ) • K.mkQ (pwL E m x b h) = (IndicesBeforeBlock blk (blk a) : ℂ) • K.mkQ (pwL E m a b h) := by
      rw [Finset.filter_filter, show (univ.filter fun x => blk x = blk a ∧ a = x) = {a} from by
        ext x; constructor <;> intro hx <;> simp_all [eq_comm], Finset.sum_singleton]
    rw [hs]
    simp only [Q, pwL, ud, IndicesBeforeBlock]
    split_ifs
    · simp only [Module.End.one_apply, map_neg, map_sum]; abel
    · simp
end TwistedTraceFormula.S.MatrixPowerCommutators
end
end
section
open Finset PowerSeries
noncomputable section
namespace TwistedTraceFormula.S.MatrixPowerCommutators
theorem sum_mul_prod_one_sub_telescope {κ : Type*} [LinearOrder κ] {R : Type*} [CommRing R] (F : κ → R) (s : Finset κ) :
    ∑ j ∈ s, F j * ∏ j' ∈ s.filter (· < j), (1 - F j') = 1 - ∏ j ∈ s, (1 - F j) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert M s hM ih =>
    have hMs : M ∉ s := fun h => lt_irrefl _ (hM M h)
    rw [Finset.sum_insert hMs, Finset.prod_insert hMs]
    have e1 : ∀ j ∈ s, (insert M s).filter (· < j) = s.filter (· < j) := by
      intro j hj
      rw [Finset.filter_insert, if_neg (not_lt.2 (hM j hj).le)]
    have e2 : (insert M s).filter (· < M) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl _)]
      exact Finset.filter_true_of_mem fun j hj => hM j hj
    rw [Finset.sum_congr rfl fun j hj => by rw [e1 j hj], ih, e2]
    ring
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → ι → Module.End ℂ V} {κ : Type*} [LinearOrder κ] {blk : ι → κ} {K : Submodule ℂ V}
theorem mkQ_shiftedBlockPow_eq_smul (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K) (i : κ) (N : ℂ) (t : ℕ) {h u : V} {c : ℂ}
    (e : K.mkQ u = c • K.mkQ h) (a b : ι) :
    K.mkQ (pwL (ShiftedBlockOperator E blk i N) t a b u) = c • K.mkQ (pwL (ShiftedBlockOperator E blk i N) t a b h) := by
  have h1 : u - c • h ∈ K := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at e; rw [e, sub_self]
  have h2 := pwL_Eb_mem hK i N t a b _ h1
  rw [map_sub, map_smul] at h2
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]; exact h2
theorem grp [Fintype κ] (i : κ) (f : ι → V) : ∑ c ∈ univ.filter (fun c => blk c < i), f c =
    ∑ j ∈ univ.filter (· < i), ∑ c ∈ univ.filter (fun c => blk c = j), f c := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun c => blk c < i)) (t := univ.filter (· < i)) (g := blk)
    (fun c hc => by simpa using hc)]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr ?_ fun _ _ => rfl
  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h ▸ hj, h⟩
variable (E blk K) in
theorem hc_blk [Fintype κ] (hc : Comm E) (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K)
    (hN : ∀ a b, blk a < blk b → ∀ v, E a b v ∈ K) (h : V) (g : κ → ℕ → ℂ)
    (hg : ∀ i t, ∑ a ∈ univ.filter (fun a => blk a = i), K.mkQ (pwL (ShiftedBlockOperator E blk i (IndicesBeforeBlock blk i)) t a a h) =
      g i t • K.mkQ h) (i : κ) : ∀ m, ∑ a ∈ univ.filter (fun a => blk a = i), K.mkQ (pwL E m a a h) =
      coeff m (mk (g i) * ∏ j ∈ univ.filter (· < i), (1 - X * mk (g j))) • K.mkQ h := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  intro m
  set S := ∑ j ∈ univ.filter (· < i), mk (g j) * ∏ j' ∈ univ.filter (· < j), (1 - X * mk (g j')) with hSdef
  have hS : ∏ j ∈ univ.filter (· < i), (1 - X * mk (g j)) = 1 - X * S := by
    have t := sum_mul_prod_one_sub_telescope (fun j => X * mk (g j)) (univ.filter (· < i))
    have t2 : ∑ j ∈ univ.filter (· < i), X * mk (g j) *
        ∏ j' ∈ (univ.filter (· < i)).filter (· < j), (1 - X * mk (g j')) = X * S := by
      rw [hSdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (univ.filter (· < i)).filter (· < j) = univ.filter (· < j) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨fun h => h.2, fun h => ⟨h.trans hj, h⟩⟩
      rw [this]; ring
    linear_combination t - t2
  have hu : ∀ k, K.mkQ (ud E blk i h k) = coeff k (1 - X * S) • K.mkQ h := by
    intro k
    cases k with
    | zero => simp [ud]
    | succ k =>
      have hc1 : coeff (k + 1) (1 - X * S) = - coeff k S := by
        rw [map_sub, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero k), zero_sub]
      rw [hc1, ud, map_neg, map_sum, grp, neg_smul, neg_inj, hSdef, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact ih j (by simpa using hj) k
  rw [Finset.sum_congr rfl fun a ha => mkQ_matrixPower_block_recursion E blk K hc hK hN h i m a a (by simpa using ha) (by simpa using ha),
    Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => mkQ_shiftedBlockPow_eq_smul hK i _ (m - k) (hu k) a a]
  simp only [← Finset.smul_sum, hg, smul_smul]
  rw [← Finset.sum_smul, hS, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_mk]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.1 hx
  rw [show m + 1 - 1 - x = m - x by omega, Nat.sub_sub_self (by omega)]
  ring
variable (E blk K) in
theorem hc_main [Fintype κ] (hc : Comm E) (hK : ∀ a b, blk a = blk b → ∀ v ∈ K, E a b v ∈ K)
    (hN : ∀ a b, blk a < blk b → ∀ v, E a b v ∈ K) (h : V) (g : κ → ℕ → ℂ)
    (hg : ∀ i t, ∑ a ∈ univ.filter (fun a => blk a = i), K.mkQ (pwL (ShiftedBlockOperator E blk i (IndicesBeforeBlock blk i)) t a a h) =
      g i t • K.mkQ h) : ∃ γ : ℕ → ℂ, 1 - X * mk γ = ∏ i, (1 - X * mk (g i)) ∧
      ∀ m, K.mkQ (∑ a, pwL E m a a h) = γ m • K.mkQ h := by
  set Γ := ∑ i, mk (g i) * ∏ j ∈ univ.filter (· < i), (1 - X * mk (g j)) with hΓ
  refine ⟨fun m => coeff m Γ, ?_, fun m => ?_⟩
  · have t := sum_mul_prod_one_sub_telescope (fun j => X * mk (g j)) (univ : Finset κ)
    have e : mk (fun m => coeff m Γ) = Γ := by ext m; simp
    rw [e, hΓ, Finset.mul_sum]
    simp only [Finset.filter_true_of_mem, ← mul_assoc] at t ⊢
    linear_combination -t
  · rw [map_sum, ← Finset.sum_fiberwise (s := univ) (g := blk)]
    simp only [hc_blk E blk K hc hK hN h g hg, ← Finset.sum_smul, hΓ, map_sum]
end TwistedTraceFormula.S.MatrixPowerCommutators
end
end
