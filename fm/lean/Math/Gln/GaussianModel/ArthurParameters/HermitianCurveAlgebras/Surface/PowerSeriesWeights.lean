import Mathlib

namespace ArthurParameters.Spectator.Surface

open PowerSeries
open scoped Polynomial

noncomputable section

variable {k : Type} [Field k] {K M D : ℕ} {i j l : ℤ}

variable (k) in
abbrev Ser : Type := k[X]⟦X⟧

def wt (K : ℕ) (j : ℤ) : Submodule k (Ser k) where
  carrier := {f | ∀ m i : ℕ, j + K * m < i → (coeff m f).coeff i = 0}
  zero_mem' := by simp
  add_mem' a b m i h := by simp [a m i h, b m i h]
  smul_mem' c _ a m i h := by simp [a m i h]

variable {f g : Ser k}

theorem wt_mono (h : f ∈ wt K i) (l : i ≤ j) : f ∈ wt K j := fun m n e => h m n (by omega)

theorem mul_wt (hf : f ∈ wt K i) (hg : g ∈ wt K j) (e : i + j ≤ l) : f * g ∈ wt K l := fun m n h => by
  simp only [coeff_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
  subst ha hb
  by_cases c : i + K * a.1 < b.1
  · rw [hf _ _ c, zero_mul]
  · rw [hg _ _ (by push_cast at h; linarith), mul_zero]

theorem mem_wt {j : ℕ} : f ∈ wt K j ↔ ∀ m, (coeff m f).natDegree ≤ j + K * m :=
  forall_congr' fun m => by rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; norm_cast

theorem C_wt {p : k[X]} (h : p.natDegree ≤ j) : C p ∈ wt K j := wt_mono (mem_wt.2 fun m => by rw [coeff_C]; split <;> simp) h

theorem one_wt : (1 : Ser k) ∈ wt K 0 := by simpa using C_wt (K := K) (j := 0) (p := (1 : k[X])) (by simp)

theorem algebraMap_wt (c : k) : algebraMap k (Ser k) c ∈ wt K 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c one_wt

theorem X_wt : (X : Ser k) ∈ wt K (-K) := fun m i h => by
  rw [coeff_X]
  split
  · subst m; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  · rfl

theorem pow_wt (h : f ∈ wt K j) : ∀ n : ℕ, f ^ n ∈ wt K (n * j)
  | 0 => by simpa using one_wt
  | n + 1 => by rw [pow_succ]; exact mul_wt (pow_wt h n) h (by push_cast; linarith)

theorem coeff_frobenius {R : Type} [CommRing R] (p : ℕ) [ExpChar R p] (e m : ℕ) (f : R⟦X⟧) :
    coeff m (f ^ p ^ e) = if p ^ e ∣ m then coeff (m / p ^ e) f ^ p ^ e else 0 := by
  have n := expChar_ne_zero R p
  have : map (iterateFrobenius R p e) (expand (p ^ e) (pow_ne_zero _ n) f) = f ^ p ^ e := MvPowerSeries.map_iterateFrobenius_expand p n f e
  rw [← this, coeff_map, coeff_expand]
  split <;> simp [iterateFrobenius_def, n]

theorem wt_of_pow {p e : ℕ} [ExpChar k p] (h : f ^ p ^ e ∈ wt K i) (l : i < p ^ e * (j + 1)) : f ∈ wt K j := fun m n c => by
  have P := expChar_pow_pos k p e
  have := h (p ^ e * m) (p ^ e * n) (by zify at P; push_cast; nlinarith)
  rw [coeff_frobenius, ite_eq_left (by simp), Nat.mul_div_cancel_left _ P, ← Polynomial.coeff_coe, Polynomial.coe_pow, coeff_frobenius, ite_eq_left (by simp),
    Nat.mul_div_cancel_left _ P, Polynomial.coeff_coe] at this
  exact eq_zero_of_pow_eq_zero this

def shift (c : k) : Ser k →ₐ[k] Ser k := mapAlgHom (Polynomial.taylorAlgHom c)

@[simp] theorem coeff_shift (c : k) (m : ℕ) : coeff m (shift c f) = Polynomial.taylor c (coeff m f) := rfl
@[simp] theorem shift_C (c : k) (p : k[X]) : shift c (C p) = C (Polynomial.taylor c p) := map_C ..
@[simp] theorem shift_X (c : k) : shift c X = X := map_X _

def toNode : Ser k →ₐ[k] k⟦X⟧⟦X⟧ := mapAlgHom (Polynomial.coeToPowerSeries.algHom k)

@[simp] theorem coeff_toNode (i m : ℕ) : coeff i (coeff m (toNode f)) = (coeff m f).coeff i := by
  simp [toNode, mapAlgHom_apply]

def swap : k⟦X⟧⟦X⟧ →ₐ[k] k⟦X⟧⟦X⟧ := .ofLinearMap
  { toFun f := mk fun m => mk fun i => coeff m (coeff i f)
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  (by ext m i; by_cases m = 0 <;> by_cases i = 0 <;> simp [*])
  fun f g => by
    ext m i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul, map_sum]
    exact Finset.sum_comm

def across (c : k) : Ser k →ₐ[k] k⟦X⟧⟦X⟧ := swap.comp (toNode.comp (shift c))

@[simp] theorem coeff_across (c : k) (i m : ℕ) : coeff i (coeff m (across c f)) = (Polynomial.taylor c (coeff i f)).coeff m := by
  simp [across, swap]

theorem across_X (c : k) : across c X = toNode (C .X) := by
  ext m i
  rw [coeff_across, coeff_toNode, coeff_X, coeff_C]
  by_cases m = 0 <;> by_cases i = 1 <;> simp [*, Polynomial.coeff_one, Polynomial.coeff_X, eq_comm]

theorem across_C (c : k) : across c (C .X) = toNode (algebraMap k _ c + X) := by
  ext m i
  rw [coeff_across, coeff_toNode, map_add, PowerSeries.algebraMap_apply, coeff_X, coeff_C, coeff_C]
  rcases m with _ | _ | m <;> by_cases i = 0 <;> simp [*, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C]

variable (k) in
def box (M D : ℕ) : Ideal k⟦X⟧⟦X⟧ where
  carrier := {f | ∀ m < M, X ^ D ∣ coeff m f}
  zero_mem' := by simp
  add_mem' a b m h := by simpa using (a m h).add (b m h)
  smul_mem' c f a m h := by
    rw [smul_eq_mul, coeff_mul]
    exact Finset.dvd_sum fun x hx => (a _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega)).mul_left _

theorem pow_mem_box {f : k⟦X⟧⟦X⟧} (h : f ∈ box k M D) (p e : ℕ) [ExpChar k p] : f ^ p ^ e ∈ box k (p ^ e * M) (p ^ e * D) := fun m l => by
  have : ExpChar k⟦X⟧ p := expChar_of_injective_algebraMap (algebraMap k _).injective p
  rw [coeff_frobenius, pow_mul']
  split
  exacts [pow_dvd_pow_of_dvd (h _ (Nat.div_lt_of_lt_mul l)) _, dvd_zero _]

def vanish (S : Finset k) : k[X] := ∏ z ∈ S, (.X - .C z)

theorem natDegree_vanish (S : Finset k) : (vanish S).natDegree = S.card := by simp [vanish]

theorem vanish_dvd {S : Finset k} {p : k[X]} (h : ∀ z ∈ S, ∀ m < M, (Polynomial.taylor z p).coeff m = 0) : vanish S ^ M ∣ p := by
  rw [vanish, ← Finset.prod_pow]
  exact Finset.prod_dvd_of_coprime (fun a _ b _ n => (Polynomial.pairwise_coprime_X_sub_C Function.injective_id n).pow) fun z hz =>
    Polynomial.X_sub_C_pow_dvd_iff.2 (Polynomial.X_pow_dvd_iff.2 (h z hz))

theorem eq_zero_of_vanish {S : Finset k} {p : k[X]} (h : vanish S ^ M ∣ p) (l : p.natDegree < S.card * M) : p = 0 :=
  Polynomial.eq_zero_of_dvd_of_natDegree_lt h (by rwa [Polynomial.natDegree_pow, natDegree_vanish, mul_comm])

end

end ArthurParameters.Spectator.Surface
