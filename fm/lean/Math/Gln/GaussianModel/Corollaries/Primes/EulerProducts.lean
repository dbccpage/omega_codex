import Gln.GaussianModel.Corollaries.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.EulerProducts

namespace ModelCorollaries.Primes

open Filter ModelCorollaries.Statement GaussianFoundations.SlidingFunctions.Consequences
open GaussianFoundations.Ideles (Place)
open Complex (I)

variable {m n : ℕ} {f g : ℂ → ℂ} {s : ℂ}

structure Tame (m : ℕ) (f : ℂ → ℂ) : Prop where
  meromorphic (s : ℂ) : 0 < s.re → MeromorphicAt f s
  analytic (s : ℂ) : 0 < s.re → s.re ≠ 1 → AnalyticAt ℂ f s
  order (s : ℂ) : 0 < s.re → s.re ≠ 1 / 2 → meromorphicOrderAt f s ≤ 0
  pole : meromorphicOrderAt f 1 = (-m : ℤ)

theorem Tame.mul (a : Tame m f) (b : Tame n g) : Tame (m + n) (f * g) := by
  have add s l := meromorphicOrderAt_mul (a.meromorphic s l) (b.meromorphic s l)
  refine ⟨fun s l => (a.1 s l).mul (b.1 s l), fun s l k => (a.2 s l k).mul (b.2 s l k), fun s l k => add s l ▸ add_nonpos (a.3 s l k) (b.3 s l k), ?_⟩
  rw [add 1 one_pos, a.pole, b.pole, ← WithTop.coe_add, Nat.cast_add, neg_add]

theorem order_eq_zero (a : AnalyticAt ℂ f s) (ne : f s ≠ 0) : meromorphicOrderAt f s = 0 := a.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 ne

theorem tame_of_analytic (a : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s) (h : ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) : Tame 0 f :=
  ⟨fun s l => (a s l).meromorphicAt, fun s l _ => a s l, fun s l k => (order_eq_zero (a s l) (mt (h s l) k)).le,
    order_eq_zero (a 1 one_pos) (mt (h 1 one_pos) (by norm_num))⟩

theorem tame_pole (τ : ℝ) (r : ℕ) : Tame (if τ = 0 then r else 0) fun s => (s - (1 + τ * I)) ^ (-r : ℤ) := by
  have a {s} (ne : s ≠ 1 + τ * I) : AnalyticAt ℂ (fun s => (s - (1 + τ * I)) ^ (-r : ℤ)) s := .fun_zpow (by fun_prop) (sub_ne_zero.2 ne)
  have order s : meromorphicOrderAt (fun s => (s - (1 + τ * I)) ^ (-r : ℤ)) s = (-(if s = 1 + τ * I then r else 0 : ℕ) : ℤ) := by
    split_ifs with h
    · subst h; exact meromorphicOrderAt_zpow_id_sub_const
    · exact order_eq_zero (a h) (zpow_ne_zero _ (sub_ne_zero.2 h))
  exact ⟨fun _ _ => by fun_prop, fun s _ k => a (by rintro rfl; simp at k), fun s _ _ => (order s).trans_le (WithTop.coe_le_coe.2 (by omega)),
    by rw [order]; simp⟩

variable {E : Type} [Field E] [NumberField E] {α β : Place E → Multiset ℂ}

structure Obeys (m : ℕ) (α : Place E → Multiset ℂ) : Prop where
  bound (v) : ∀ z ∈ α v, ‖z‖ ≤ 1
  prod : ∃ f, Tame m f ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v => factor v (α v) s) (f s)

theorem factor_eq (α : Place E → Multiset ℂ) (v) : factor v (α v) = eulerFactor α v := funext fun _ => Multiset.prod_map_inv

theorem obeys_zero : Obeys 0 fun _ : Place E => 0 :=
  ⟨by simp, fun _ => 1, tame_of_analytic (fun _ _ => analyticAt_const) (by simp), fun _ _ => hasProd_one⟩

theorem Obeys.add : Obeys m α → Obeys n β → Obeys (m + n) fun v => α v + β v := fun ⟨a, _, t, p⟩ ⟨b, _, u, q⟩ =>
  ⟨fun v z k => (Multiset.mem_add.1 k).elim (a v z) (b v z), _, t.mul u, fun s l => ((p s l).mul (q s l)).congr_fun fun v => by
    rw [factor, Multiset.map_add, Multiset.prod_add]; rfl⟩

theorem Obeys.congr (h : Obeys m α) (b : ∀ v, ∀ z ∈ β v, ‖z‖ ≤ 1) (e : ∀ᶠ v in cofinite, α v = β v) : Obeys m β := by
  obtain ⟨a, f, t, p⟩ := h
  have old v : factor v (α v) ∈ units := factor_eq α v ▸ eulerFactor_mem (a v)
  have new v : factor v (β v) ∈ units := factor_eq β v ▸ eulerFactor_mem (b v)
  have unit := prod_mem (t := (eventually_cofinite.1 e).toFinset) fun v _ => mul_mem (inv_mem_units (old v)) (new v)
  refine ⟨b, _, t.mul (tame_of_analytic (fun s l => (unit s l).1) fun s l z => ((unit s l).2 z).elim), fun s l => ?_⟩
  have ne v := (old v s (one_pos.trans l)).2
  rw [Pi.mul_apply, Finset.prod_apply]
  refine ((p s l).mul (hasProd_prod_of_ne_finset_one fun v k => ?_)).congr_fun fun v => (mul_inv_cancel_left₀ (ne v) _).symm
  rw [← show α v = β v by simpa using k]; exact inv_mul_cancel₀ (ne v)

theorem Obeys.inHalfPlane (h : Obeys m α) (e : ∀ᶠ v in cofinite, α v = β v) {S : Finset (Place E)} (good : ∀ v ∉ S, ∀ z ∈ β v, ‖z‖ ≤ 1) :
    ∃ f, InHalfPlane S β f ∧ meromorphicOrderAt f 1 = (-m : ℤ) := by
  classical
  obtain ⟨-, f, t, p⟩ := h.congr (β := fun v => if v ∈ S then 0 else β v) (fun v => by split_ifs with k; exacts [by simp, good v k])
    ((e.and S.eventually_cofinite_notMem).mono fun v e => by simp [e])
  refine ⟨f, ⟨fun s l => ?_, t.1, t.2, fun s l k => by_contra fun ne => k.not_ge (t.order s l ne)⟩, t.pole⟩
  exact ((Subtype.val_injective.hasProd_iff fun v k => by simp [show v ∈ S by simpa using k, factor]).2 (p s l)).congr_fun fun v => by simp [v.2]

theorem obeys_twist {d r F} (h : IsLFunction .univ α d r F) (b : ∀ v, ∀ z ∈ α v, ‖z‖ ≤ 1) (τ : ℝ) :
    Obeys (if τ = 0 then r else 0) fun v => (α v).map (· * (v.asIdeal.absNorm : ℂ) ^ (τ * I)) := by
  have pos (v : Place E) : 0 < v.asIdeal.absNorm := two_pos.trans_le (two_le_normOf v)
  have tame : Tame 0 fun s => F (s - τ * I) := tame_of_analytic
    (fun s l => (h.holomorphic.analyticAt ((GaussianFoundations.Zeros.LFun.isOpen_re 0).mem_nhds (by simpa))).comp (by fun_prop))
    fun s l z => by simpa using h.riemann _ (by simpa) z
  refine ⟨fun v => Multiset.forall_mem_map_iff.2 fun z k => ?_, _, (tame_pole τ r).mul tame, fun s l => ?_⟩
  · simpa [Complex.norm_natCast_cpow_of_pos (pos v)] using b v z k
  rw [Pi.mul_apply, zpow_neg, zpow_natCast, inv_mul_eq_div, sub_add_eq_sub_sub_swap, ← (Equiv.Set.univ _).hasProd_iff]
  refine (h.hasProd _ (by simpa)).congr_fun fun v => ?_
  rw [← factor_eq, Function.comp, factor, factor, Multiset.map_map, neg_sub, sub_eq_add_neg _ s, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (pos v).ne')]
  simp only [Function.comp, mul_assoc]; rfl

end ModelCorollaries.Primes
