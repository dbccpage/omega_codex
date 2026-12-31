import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs

noncomputable section
namespace FiniteCoverTheory.Completion
open Filter Complex
open scoped ComplexConjugate
variable {f g : ℂ → ℂ} {s x : ℂ} {α α' : Nat.Primes → Multiset ℂ} {μ μ' a : Multiset ℂ} {M M' : Nat.Primes → ℂ → ℂ}

def factor (a : Multiset ℂ) (p : Nat.Primes) (s : ℂ) : ℂ := (a.map fun x => (1 - x * (p : ℂ) ^ (-s))⁻¹).prod

theorem norm_term_lt (p : Nat.Primes) (l : ‖x‖ ≤ 1) (h : 0 < s.re) : ‖x * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, norm_natCast_cpow_of_pos p.2.pos]
  exact (mul_le_of_le_one_left (by positivity) l).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.2.one_lt) (by simpa))

theorem factor_eq_exp (p : Nat.Primes) (l : ∀ x ∈ a, ‖x‖ ≤ 1) (h : 0 < s.re) :
    factor a p s = exp (∑' j : ℕ+, (a.map (· ^ (j : ℕ))).sum / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)) := by
  suffices ∃ y, HasSum (fun j : ℕ+ => (a.map (· ^ (j : ℕ))).sum / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)) y ∧ factor a p s = exp y from
    this.elim fun _ h => h.1.tsum_eq ▸ h.2
  induction a using Multiset.induction with
  | empty => exact ⟨0, by simp [factor]⟩
  | cons x a ih =>
    obtain ⟨y, k, e⟩ := ih (by grind)
    have n := norm_term_lt p (l x (by simp)) h
    have t := (PNat.coe_injective.hasSum_iff fun j m => by cases j; exacts [by simp, (m ⟨⟨_, Nat.succ_pos _⟩, rfl⟩).elim]).2 (hasSum_taylorSeries_neg_log n)
    refine ⟨_, (t.add k).congr_fun fun j => ?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp, neg_mul_comm, cpow_nat_mul]; ring
    · rw [exp_add, ← e, exp_neg, exp_log (sub_ne_zero.2 fun e => by simp [← e] at n), factor, Multiset.map_cons, Multiset.prod_cons, factor]

def IsExtra (f : ℂ → ℂ) : Prop := ∃ E : Multiset (Nat.Primes × ℂ × ℤ), (∀ e ∈ E, ‖e.2.1‖ ≤ 1) ∧
  ∀ s : ℂ, 1 < s.re → f s = (E.map fun e => (1 - e.2.1 * (e.1 : ℂ) ^ (-s)) ^ e.2.2).prod

namespace IsExtra

theorem one : IsExtra 1 := ⟨0, by simp⟩

theorem congr (h : IsExtra f) (e : ∀ s : ℂ, 1 < s.re → g s = f s) : IsExtra g := h.imp fun _ h => ⟨h.1, fun s l => (e s l).trans (h.2 s l)⟩

theorem mul : IsExtra f → IsExtra g → IsExtra (f * g) := fun ⟨E, l, e⟩ ⟨F, k, f⟩ =>
  ⟨E + F, fun x m => (Multiset.mem_add.1 m).elim (l x) (k x), by simp +contextual [e, f]⟩

theorem inv : IsExtra f → IsExtra f⁻¹ := fun ⟨E, l, e⟩ =>
  ⟨E.map fun e => (e.1, e.2.1, -e.2.2), Multiset.forall_mem_map_iff.2 l, by simp +contextual [e]⟩

theorem prod {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, IsExtra (f i)) : IsExtra (∏ i ∈ S, f i) :=
  S.prod_induction f _ (fun _ _ => mul) one fun i _ => h i

protected theorem factor (p : Nat.Primes) (l : ∀ x ∈ a, ‖x‖ ≤ 1) : IsExtra (factor a p) :=
  ⟨a.map (p, ·, -1), Multiset.forall_mem_map_iff.2 l, by simp [factor]⟩

theorem ne_zero (h : IsExtra f) (l : 1 < s.re) : f s ≠ 0 := by
  obtain ⟨E, n, e⟩ := h
  rw [e s l, Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  exact fun ⟨e, m, z⟩ => (norm_term_lt e.1 (n e m) (one_pos.trans l)).ne (by rw [← sub_eq_zero.1 (eq_zero_of_zpow_eq_zero z), norm_one])

theorem exists_ratio (h : ∀ p, IsExtra (M p)) (h' : ∀ p, IsExtra (M' p)) (e : ∀ᶠ p in cofinite, ∀ s : ℂ, 1 < s.re → M p s = M' p s) :
    ∃ f, IsExtra f ∧ ∀ s : ℂ, 1 < s.re → ∀ P, HasProd (M · s) P → ∃ P', HasProd (M' · s) P' ∧ P = f s * P' := by
  let S := (eventually_cofinite.1 e).toFinset
  refine ⟨_, (prod S h).mul (prod S h').inv, fun s l P k => ⟨_, k.congr_cofinite₀ (s := S) (fun p _ => (h p).ne_zero l)
    fun p n => by_contra fun k => n ((Set.Finite.mem_toFinset _).2 fun h => k (h s l)), ?_⟩⟩
  have a := (prod S h).ne_zero l
  have b := (prod S h').ne_zero l
  simp only [Finset.prod_apply, Pi.mul_apply, Pi.inv_apply] at *
  field_simp

end IsExtra

def zero : Completion 0 0 := ⟨0, by simp, 0, 1, one_pos, 1, norm_one, 1, differentiable_const 1, by simp, by simp, by simp⟩

def add (h : Completion α μ) (k : Completion α' μ') : Completion (α + α') (μ + μ') where
  extra := h.extra + k.extra
  norm_extra e m := (Multiset.mem_add.1 m).elim (h.norm_extra e) (k.norm_extra e)
  poles := h.poles + k.poles
  Q := h.Q * k.Q
  Q_pos := mul_pos h.Q_pos k.Q_pos
  η := h.η * k.η
  norm_η := by simp [norm_η]
  Ξ s := h.Ξ s * k.Ξ s
  entire := h.entire.mul k.entire
  riemann s e := (mul_eq_zero.1 e).elim (h.riemann s) (k.riemann s)
  equation s := by rw [h.equation s, k.equation s, map_mul]; ring
  hasProd s l := by
    obtain ⟨P, p, e⟩ := h.hasProd s l
    obtain ⟨P', p', e'⟩ := k.hasProd s l
    simp only [e, e', Pi.add_apply, Multiset.map_add, Multiset.prod_add, ofReal_mul, mul_cpow_ofReal_nonneg h.Q_pos.le k.Q_pos.le]
    exact ⟨_, p.mul p', by ring⟩

def shift (h : Completion α μ) (β : ℝ) : Completion (fun p => (α p).map ((p : ℂ) ^ (β * I) * ·)) (μ.map (· - β * I)) where
  extra := h.extra.map fun e => (e.1, (e.1 : ℂ) ^ (β * I) * e.2.1, e.2.2)
  norm_extra := Multiset.forall_mem_map_iff.2 fun e m => by simpa [norm_natCast_cpow_of_pos e.1.2.pos] using h.norm_extra e m
  poles := h.poles.map (β + ·)
  Q := h.Q
  Q_pos := h.Q_pos
  η := h.η * (h.Q ^ (β * I) / conj (h.Q ^ (β * I) : ℂ))
  norm_η := by simp [norm_η, h.Q_pos.ne']
  Ξ s := h.Q ^ (β * I) * h.Ξ (s - β * I)
  entire := by have := h.entire; fun_prop
  riemann s e := by simpa using h.riemann (s - β * I) (by simpa [h.Q_pos.ne'] using e)
  equation s := by
    have : conj (h.Q ^ (β * I) : ℂ) ≠ 0 := by simp [h.Q_pos.ne']
    rw [h.equation, map_mul, show 1 - conj (s - β * I) = 1 - conj s - β * I by simp [sub_sub]]; field_simp
  hasProd s l := by
    obtain ⟨P, p, e⟩ := h.hasProd (s - β * I) (by simpa)
    have t (p : Nat.Primes) (x : ℂ) : (p : ℂ) ^ (β * I) * x * p ^ (-s) = x * p ^ (-(s - β * I)) := by
      rw [neg_sub, sub_eq_add_neg, cpow_add _ _ (mod_cast p.2.ne_zero)]; ring
    have q : (h.Q : ℂ) ^ s = h.Q ^ (β * I) * h.Q ^ (s - β * I) := by rw [← cpow_add _ _ (mod_cast h.Q_pos.ne'), add_sub_cancel]
    simp only [Multiset.map_map, Function.comp, t, e, q, ofReal_add, add_mul, ← sub_sub, sub_add_eq_add_sub, add_sub_assoc]
    exact ⟨P, p, by ring⟩

theorem congr (h : Completion α μ) (e : α =ᶠ[cofinite] α') (l : ∀ p, ∀ x ∈ α p, ‖x‖ ≤ 1) (l' : ∀ p, ∀ x ∈ α' p, ‖x‖ ≤ 1) :
    Nonempty (Completion α' μ) := by
  obtain ⟨f, ⟨E, n, k⟩, r⟩ := IsExtra.exists_ratio (fun p => .factor p (l p)) (fun p => .factor p (l' p)) (e.mono (by simp +contextual))
  refine ⟨{ h with extra := h.extra + E, norm_extra := fun e m => (Multiset.mem_add.1 m).elim (h.norm_extra e) (n e), hasProd := fun s l => ?_ }⟩
  obtain ⟨P, p, e⟩ := h.hasProd s l
  obtain ⟨P', p', rfl⟩ := r s l P p
  exact ⟨P', p', by rw [e, k s l, Multiset.map_add, Multiset.prod_add]; ring⟩

theorem of_equation {r} (h : QuaternionForms.HasEquation (fun s => (μ.map fun m => Gammaℝ (s + m)).prod) M r) (x : ∀ p, IsExtra (M p))
    (l : ∀ p, ∀ x ∈ α p, ‖x‖ ≤ 1) (e : ∀ᶠ p in cofinite, ∀ s : ℂ, 1 < s.re → M p s = factor (α p) p s) : Nonempty (Completion α μ) := by
  obtain ⟨f, ⟨E, n, k⟩, ratio⟩ := IsExtra.exists_ratio x (fun p => .factor p (l p)) e
  obtain ⟨Q, η, Ξ, pos, norm, d, z, eq, prod⟩ := h
  refine ⟨E, n, .replicate r 0, Q, pos, η, norm, Ξ, d, z, eq, fun s l => ?_⟩
  obtain ⟨P, p, e⟩ := prod s l
  obtain ⟨P', p', rfl⟩ := ratio s l P p
  exact ⟨P', p', by rw [e, k s l, Multiset.map_replicate, Multiset.prod_replicate, ofReal_zero, zero_mul, sub_zero]; simp only [mul_assoc]⟩

end FiniteCoverTheory.Completion
