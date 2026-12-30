import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries

variable {σ τ Q Q' : Type} [CommRing Q] [CommRing Q']

namespace Model
variable {f h : MvPowerSeries σ Q} {m n : ℕ}

theorem constantCoeff_subst_of_zero [Finite σ] {x : σ → MvPowerSeries τ Q}
    (h0 : ∀ a, constantCoeff (x a) = 0) (f : MvPowerSeries σ Q) :
    constantCoeff (subst x f) = constantCoeff f := by
  have hx := hasSubst_of_constantCoeff_zero h0
  have := constantCoeff_subst_eq_zero hx h0 (f := f - C (constantCoeff f)) (by simp)
  rwa [subst_sub hx, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at this

theorem constantCoeff_pderiv (k : σ) (f : MvPowerSeries σ Q) :
    constantCoeff (pderiv k f) = coeff (Finsupp.single k 1) f := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]

theorem map_pderiv (φ : Q →+* Q') (k : σ) (f : MvPowerSeries σ Q) :
    map φ (pderiv k f) = pderiv k (map φ f) := by
  ext d
  simp [coeff_pderiv]

theorem pderiv_mul_eq (k : σ) (f h : MvPowerSeries σ Q) :
    pderiv k (f * h) = pderiv k f * h + f * pderiv k h := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem algHom_C (ψ : MvPowerSeries σ Q →ₐ[Q] MvPowerSeries τ Q) (c : Q) : ψ (C c) = C c :=
  ψ.commutes c

theorem eq_of_map_eq {J : Type} {φ : J → Q →+* Q'} (hφ : ∀ a b, (∀ s, φ s a = φ s b) → a = b)
    (e : ∀ s, map (φ s) f = map (φ s) h) : f = h :=
  ext fun d => hφ _ _ fun s => congrArg (coeff d) (e s)

theorem exists_eq_add_single {d : σ →₀ ℕ} (hd : d ≠ 0) : ∃ e i, d = e + Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  exact ⟨_, i, (Finsupp.sub_add_single_one_cancel hi).symm⟩

variable (σ Q n) in
def vanishing : Ideal (MvPowerSeries σ Q) where
  carrier := {f | n ≤ f.order}
  zero_mem' := by simp
  add_mem' hf hh := (le_min hf hh).trans min_order_le_add
  smul_mem' _ _ hf := le_trans hf (le_add_self.trans le_order_mul)

theorem mem_vanishing : f ∈ vanishing σ Q n ↔ ∀ d : σ →₀ ℕ, d.degree < n → coeff d f = 0 :=
  ⟨fun hf _ hd => coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) hf), nat_le_order⟩

theorem mem_vanishing_zero : f ∈ vanishing σ Q 0 := by simp [mem_vanishing]

theorem mem_vanishing_one : f ∈ vanishing σ Q 1 ↔ constantCoeff f = 0 :=
  one_le_order_iff_constCoeff_eq_zero

theorem vanishing_anti (hmn : m ≤ n) : vanishing σ Q n ≤ vanishing σ Q m := fun _ hf =>
  mem_vanishing.2 fun d hd => mem_vanishing.1 hf d (hd.trans_le hmn)

theorem mul_mem_vanishing (hf : f ∈ vanishing σ Q m) (hh : h ∈ vanishing σ Q n) :
    f * h ∈ vanishing σ Q (m + n) :=
  le_trans (by push_cast; exact add_le_add hf hh) le_order_mul

theorem eq_of_sub_mem_vanishing (e : ∀ n, f - h ∈ vanishing σ Q n) : f = h :=
  sub_eq_zero.1 <| ext fun d => mem_vanishing.1 (e (d.degree + 1)) d (Nat.lt_succ_self _)

theorem monomial_mem_vanishing (d : σ →₀ ℕ) (c : Q) : monomial d c ∈ vanishing σ Q d.degree :=
  mem_vanishing.2 fun _ he => coeff_monomial_ne (fun k => he.ne (congrArg _ k)) c

theorem exists_limit {F : ℕ → MvPowerSeries σ Q} (hF : ∀ n, F (n + 1) - F n ∈ vanishing σ Q n) :
    ∃ f, ∀ n, f - F n ∈ vanishing σ Q n := by
  let f : MvPowerSeries σ Q := fun d => coeff d (F (d.degree + 1))
  refine ⟨f, fun n => mem_vanishing.2 fun d hd => ?_⟩
  rw [map_sub, sub_eq_zero]
  induction n, hd using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [ih, eq_comm, ← sub_eq_zero, ← map_sub, mem_vanishing.1 (hF n) d hn]

section logarithm
variable [Algebra ℚ Q]

def logSeries (f : MvPowerSeries σ Q) : MvPowerSeries σ Q := (PowerSeries.log Q).subst (f - 1)

theorem logSeries_eq : logSeries f = subst (fun _ : Unit => f - 1) (PowerSeries.log Q) := rfl

theorem constantCoeff_logSeries (hf : constantCoeff f = 1) : constantCoeff (logSeries f) = 0 := by
  rw [logSeries_eq, constantCoeff_subst_of_zero (by simp [hf])]
  exact PowerSeries.constantCoeff_log

theorem subst_logSeries {x : σ → MvPowerSeries τ Q} (hx : HasSubst x) (hf : constantCoeff f = 1) :
    subst x (logSeries f) = logSeries (subst x f) := by
  rw [logSeries_eq, logSeries_eq,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp [hf])) hx,
    ← coe_substAlgHom hx, map_sub, map_one]

theorem pderiv_logSeries (hf : constantCoeff f = 1) (k : σ) :
    pderiv k (logSeries f) * f = pderiv k f := by
  have h0 : ∀ _ : Unit, constantCoeff (f - 1) = 0 := by simp [hf]
  have e : pderiv () (PowerSeries.log Q) * (1 + X ()) = 1 :=
    PowerSeries.derivative_log_mul_one_add_X
  have e' := congrArg (substAlgHom (R := Q) (hasSubst_of_constantCoeff_zero h0)) e
  rw [map_mul, map_add, map_one, substAlgHom_X, substAlgHom_apply] at e'
  rw [logSeries_eq, pderiv_subst h0, Fintype.sum_unique, map_sub, pderiv_one]
  linear_combination pderiv k f * e'

theorem logSeries_mul (hf : constantCoeff f = 1) (hh : constantCoeff h = 1) :
    logSeries (f * h) = logSeries f + logSeries h := by
  have := IsAddTorsionFree.of_module_rat Q
  have h1 : constantCoeff (f * h) = 1 := by simp [hf, hh]
  refine pderiv.ext (fun k => ?_) (by simp [constantCoeff_logSeries, hf, hh])
  refine (isUnit_iff_constantCoeff.2 (h1 ▸ isUnit_one)).mul_left_inj.1 ?_
  rw [pderiv_logSeries h1, map_add, pderiv_mul_eq]
  linear_combination -h * pderiv_logSeries hf k - f * pderiv_logSeries hh k

theorem eq_of_logSeries_eq (hf : constantCoeff f = 1) (hh : constantCoeff h = 1)
    (e : logSeries f = logSeries h) : f = h := by
  have := IsAddTorsionFree.of_module_rat Q
  obtain ⟨q, rfl⟩ : f ∣ h := (isUnit_iff_constantCoeff.2 (hf ▸ isUnit_one)).dvd
  have hq : constantCoeff q = 1 := by simpa [hf] using hh
  rw [logSeries_mul hf hq, left_eq_add] at e
  rw [show q = 1 from pderiv.ext (fun k => by simp [← pderiv_logSeries hq k, e]) (by simp [hq]),
    mul_one]

end logarithm
end Model
open Model

variable [DecidableEq σ]

structure IsTangent (x : σ → MvPowerSeries σ Q) : Prop where
  constantCoeff_eq : ∀ i, constantCoeff (x i) = 0
  coeff_eq : ∀ i j, coeff (Finsupp.single j 1) (x i) = if i = j then 1 else 0

namespace IsTangent
variable {x : σ → MvPowerSeries σ Q} (h : IsTangent x)
include h

protected theorem map (φ : Q →+* Q') : IsTangent fun i => map φ (x i) :=
  ⟨by simp [h.constantCoeff_eq], by simp [h.coeff_eq]⟩

theorem sub_X_mem (i : σ) : x i - X i ∈ vanishing σ Q 2 := mem_vanishing.2 fun d hd => by
  obtain rfl | h0 := eq_or_ne d 0
  · simp [h.constantCoeff_eq]
  obtain ⟨e, j, rfl⟩ := exists_eq_add_single h0
  obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by
    rw [map_add, Finsupp.degree_single] at hd; omega)
  simp [h.coeff_eq, coeff_index_single_X, eq_comm]

variable [Fintype σ]

theorem hasSubst : HasSubst x := hasSubst_of_constantCoeff_zero h.constantCoeff_eq

theorem subst_monomial_sub_mem (d : σ →₀ ℕ) :
    subst x (monomial d (1 : Q)) - monomial d 1 ∈ vanishing σ Q (d.degree + 1) := by
  induction hn : d.degree generalizing d with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff d).1 hn, monomial_zero_eq_C_apply, subst_C, sub_self]
    exact zero_mem _
  | succ n ih =>
    obtain ⟨e, i, rfl⟩ := exists_eq_add_single (d := d) (by rintro rfl; simp at hn)
    obtain rfl : e.degree = n := by simpa using hn
    rw [← mul_one (1 : Q), ← monomial_mul_monomial, ← X_def, subst_mul h.hasSubst,
      subst_X h.hasSubst]
    convert add_mem (mul_mem_vanishing (ih e rfl) (mem_vanishing_one.2 (h.constantCoeff_eq i)))
      (mul_mem_vanishing (n := 2) (monomial_mem_vanishing e 1) (h.sub_X_mem i)) using 1
    ring

theorem subst_sub_mem {f : MvPowerSeries σ Q} {n : ℕ} (hf : f ∈ vanishing σ Q n) :
    subst x f - f ∈ vanishing σ Q (n + 1) := mem_vanishing.2 fun e he => by
  have key (d : σ →₀ ℕ) : coeff d f • coeff e (d.prod fun s k => x s ^ k) =
      coeff d f * coeff e (monomial d (1 : Q)) := by
    obtain hd | hd := lt_or_ge d.degree n
    · simp [mem_vanishing.1 hf d hd]
    have := mem_vanishing.1 (h.subst_monomial_sub_mem d) e (by omega)
    rw [subst_monomial h.hasSubst, map_one, one_mul, map_sub, sub_eq_zero] at this
    rw [this, smul_eq_mul]
  rw [map_sub, coeff_subst h.hasSubst, finsum_congr key,
    finsum_eq_single _ e fun d hd => by rw [coeff_monomial_ne hd.symm, mul_zero]]
  simp

theorem bijective : Function.Bijective (subst x : MvPowerSeries σ Q → _) := by
  refine ⟨fun f f' e => eq_of_sub_mem_vanishing fun n => ?_, fun t => ?_⟩
  · induction n with
    | zero => exact mem_vanishing_zero
    | succ n ih => simpa [subst_sub h.hasSubst, e] using neg_mem (h.subst_sub_mem ih)
  let F : ℕ → MvPowerSeries σ Q := Nat.rec 0 fun _ f => f + (t - subst x f)
  have hs (n) : F (n + 1) = F n + (t - subst x (F n)) := rfl
  have hF (n) : t - subst x (F n) ∈ vanishing σ Q n := by
    induction n with
    | zero => exact mem_vanishing_zero
    | succ n ih =>
      convert neg_mem (h.subst_sub_mem ih) using 1
      rw [hs, subst_add h.hasSubst]
      ring
  obtain ⟨f, hf⟩ := exists_limit (F := F) fun n => by simpa only [hs, add_sub_cancel_left] using hF n
  refine ⟨f, eq_of_sub_mem_vanishing fun n => ?_⟩
  convert sub_mem (add_mem (vanishing_anti n.le_succ (h.subst_sub_mem (hf n))) (hf n)) (hF n) using 1
  rw [subst_sub h.hasSubst]
  ring

def inverse (i : σ) : MvPowerSeries σ Q := (h.bijective.2 (X i)).choose

theorem subst_inverse (i : σ) : subst x (h.inverse i) = X i := (h.bijective.2 (X i)).choose_spec

theorem isTangent_inverse : IsTangent h.inverse := by
  have h0 (i) : constantCoeff (h.inverse i) = 0 := by
    rw [← constantCoeff_subst_of_zero h.constantCoeff_eq, h.subst_inverse, constantCoeff_X]
  refine ⟨h0, fun i j => ?_⟩
  have := mem_vanishing.1 (h.subst_sub_mem (mem_vanishing_one.2 (h0 i))) (.single j 1) (by simp)
  rw [h.subst_inverse, map_sub, sub_eq_zero] at this
  simp [← this, coeff_index_single_X, eq_comm]

def expand : MvPowerSeries σ Q →ₐ[Q] MvPowerSeries σ Q := substAlgHom h.isTangent_inverse.hasSubst

theorem expand_apply (f : MvPowerSeries σ Q) : h.expand f = subst h.inverse f := substAlgHom_apply ..

theorem expand_X (i : σ) : h.expand (X i) = h.inverse i := substAlgHom_X ..

theorem constantCoeff_expand (f : MvPowerSeries σ Q) : constantCoeff (h.expand f) = constantCoeff f := by
  rw [expand_apply, constantCoeff_subst_of_zero h.isTangent_inverse.constantCoeff_eq]

theorem subst_expand (f : MvPowerSeries σ Q) : subst x (h.expand f) = f := by
  rw [expand_apply, subst_comp_subst_apply h.isTangent_inverse.hasSubst h.hasSubst]
  simp [h.subst_inverse, subst_self]

theorem expand_subst (f : MvPowerSeries σ Q) : h.expand (subst x f) = f :=
  h.bijective.1 (h.subst_expand _)

theorem expand_self (i : σ) : h.expand (x i) = X i := by
  simpa only [subst_X h.hasSubst] using h.expand_subst (X i)

theorem pderiv_expand (f : MvPowerSeries σ Q) (a : σ) :
    pderiv a (h.expand f) = ∑ k, h.expand (pderiv k f) * pderiv a (h.inverse k) := by
  simp only [expand_apply, pderiv_subst h.isTangent_inverse.constantCoeff_eq]

theorem expand_pderiv (f : MvPowerSeries σ Q) (k : σ) :
    h.expand (pderiv k f) = ∑ a, pderiv a (h.expand f) * h.expand (pderiv k (x a)) := by
  conv_lhs => rw [← h.subst_expand f]
  simp only [pderiv_subst h.constantCoeff_eq, map_sum, map_mul, h.expand_subst]

theorem eq_of_subst_eq {A B : σ → MvPowerSeries τ Q} (hA : HasSubst A) (hB : HasSubst B)
    (e : ∀ i, subst A (x i) = subst B (x i)) : A = B := funext fun i => by
  rw [← subst_X (R := Q) hA, ← subst_X (R := Q) hB, ← h.subst_inverse,
    subst_comp_subst_apply h.hasSubst hA, subst_comp_subst_apply h.hasSubst hB, funext e]

end IsTangent

end MainClauses.AnabelianReciprocity.ProP.Comparison
