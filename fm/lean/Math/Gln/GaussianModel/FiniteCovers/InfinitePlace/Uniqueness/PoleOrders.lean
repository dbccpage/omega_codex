import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs
import Gln.GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Progression

noncomputable section
namespace FiniteCoverTheory.Completion
open Filter Topology Complex Maass.Further.Relation
variable {f g : ℂ → ℂ} {s : ℂ} {a b : ℤ} {α α' : Nat.Primes → Multiset ℂ} {μ μ' : Multiset ℂ}

structure Reduced (f : ℂ → ℂ) (s : ℂ) (a : ℤ) : Prop where
  meromorphic : Meromorphic f
  out : ∃ D : Nat.Primes →₀ ℤ, HasOrder f s (a + D.degree) ∧ ∀ p : Nat.Primes, ∀ᶠ n in cofinite, HasOrder f (point p s n) (D p)

namespace Reduced

theorem of_entire (d : Differentiable ℂ f) (h : ∀ z : ℂ, z.re = s.re → f z ≠ 0) : Reduced f s 0 :=
  ⟨fun z => (d.analyticAt z).meromorphicAt, 0, by simpa using HasOrder.zero (d.analyticAt s) (h s rfl),
    fun _ => .of_forall fun _ => .zero (d.analyticAt _) (h _ (point_re _))⟩

theorem mul (h : Reduced f s a) (k : Reduced g s b) : Reduced (fun z => f z * g z) s (a + b) := by
  obtain ⟨m, D, o, e⟩ := h
  obtain ⟨m', D', o', e'⟩ := k
  exact ⟨m.mul m', D + D', by rw [map_add, add_add_add_comm]; exact o.mul o', fun p => ((e p).and (e' p)).mono fun _ h => h.1.mul h.2⟩

theorem inv (h : Reduced f s a) : Reduced (fun z => (f z)⁻¹) s (-a) := by
  obtain ⟨m, D, o, e⟩ := h
  exact ⟨m.inv, -D, by rw [map_neg, ← neg_add]; exact o.inv, fun p => (e p).mono fun _ h => h.inv⟩

theorem prod {ι : Type} (t : Multiset ι) {f : ι → ℂ → ℂ} {a : ι → ℤ} (h : ∀ i, Reduced (f i) s (a i)) :
    Reduced (fun z => (t.map (f · z)).prod) s (t.map a).sum := by
  induction t using Multiset.induction with
  | empty => simpa using of_entire (s := s) (differentiable_const 1) (by simp)
  | cons i t ih => simpa using (h i).mul ih

theorem zpow (h : Reduced f s 0) (n : ℤ) : Reduced (f · ^ n) s 0 := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using prod (.range n) fun _ => h
  · simpa using (prod (.range n) fun _ => h).inv

theorem unique (h : Reduced f s a) (k : Reduced g s b) (e : ∀ z : ℂ, 1 < z.re → f z = g z) : a = b := by
  obtain ⟨m, D, o, l⟩ := h
  obtain ⟨m', D', o', l'⟩ := k
  have same {z a b} (h : HasOrder f z a) (k : HasOrder g z b) : a = b := by
    have := meromorphicOrderAt_eq_top_iff.1 <| order_eq_top (m.sub m') (x := 2) (meromorphicOrderAt_eq_top_iff.2 <| nhdsWithin_le_nhds <|
      ((continuous_re.tendsto 2).eventually_const_lt (by simp)).mono fun z l => sub_eq_zero.2 (e z l)) z
    exact WithTop.coe_injective (h.eq.symm.trans ((meromorphicOrderAt_congr (this.mono fun _ => sub_eq_zero.1)).trans k.eq))
  obtain rfl : D = D' := Finsupp.ext fun p => ((l p).and (l' p)).exists.elim fun _ h => same h.1 h.2
  simpa using same o o'

theorem euler (p : Nat.Primes) (x s : ℂ) : Reduced (fun z => 1 - x * (p : ℂ) ^ (-z)) s 0 := by
  refine ⟨fun z => (hasOrder_linear p.2 x z).1, .single p (if x * (p : ℂ) ^ (-s) = 1 then 1 else 0),
    by rw [zero_add, Finsupp.degree_single]; exact hasOrder_linear p.2 x s, fun q => ?_⟩
  obtain rfl | n := eq_or_ne p q
  · exact .of_forall fun n => by simpa [cpow_point p.2] using hasOrder_linear p.2 x (point p s n)
  · simpa [n] using hasOrder_other q.2 p.2 (Nat.Primes.coe_nat_injective.ne n) (P := 1 - .C x * .X) (fun e => by simpa using congr(Polynomial.eval 0 $e)) s

theorem of_line (d : Differentiable ℂ f) (y : ℝ) (h : ∀ z, f z = 0 → z.im = y) (o : HasOrder f s a) : Reduced f s a :=
  ⟨fun z => (d.analyticAt z).meromorphicAt, 0, by simpa, fun p => (eventually_im_ne p.2 s y).mono fun _ n => .zero (d.analyticAt _) (mt (h _) n)⟩

theorem linear (c s : ℂ) : Reduced (· - c) s (if s = c then 1 else 0) := by
  refine of_line (by fun_prop) c.im (by simp [sub_eq_zero]) ?_
  split_ifs with h
  exacts [.one (by fun_prop) (sub_eq_zero.2 h) (by simp), .zero (by fun_prop) (sub_ne_zero.2 h)]

theorem exists_gamma (m s : ℂ) : ∃ a, Reduced (fun z => Gammaℝ (z + m)) s a := by
  have d : Differentiable ℂ fun z => (Gammaℝ (z + m))⁻¹ := differentiable_Gammaℝ_inv.comp (by fun_prop)
  have M : Meromorphic _ := fun z => (d.analyticAt z).meromorphicAt
  obtain ⟨a, e⟩ := WithTop.ne_top_iff_exists.1 fun e => WithTop.coe_ne_top <|
    (HasOrder.zero (d.analyticAt (1 - m)) (by simp)).eq.symm.trans (order_eq_top M (x := s) e _)
  refine ⟨-a, by simpa using (of_line d (-m.im) (fun z e => by
    obtain ⟨n, e⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 e)
    simpa [eq_neg_iff_add_eq_zero] using congrArg im e) ⟨M s, e.symm⟩).inv⟩

end Reduced

def gammaOrder (s m : ℂ) : ℤ := (Reduced.exists_gamma m s).choose

theorem Reduced.gamma (s m : ℂ) : Reduced (fun z => Gammaℝ (z + m)) s (gammaOrder s m) := (Reduced.exists_gamma m s).choose_spec

theorem gammaOrder_eq_zero {m : ℂ} (l : 0 ≤ m.re) (h : 0 < s.re) : gammaOrder s m = 0 :=
  (Reduced.gamma s m).unique (Reduced.of_entire (f := fun z => (Gammaℝ (z + m))⁻¹) (differentiable_Gammaℝ_inv.comp (by fun_prop))
    fun z e => inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith))).inv (by simp)

theorem gammaOrder_add_two (s m : ℂ) : gammaOrder (s + 2) m = gammaOrder s m + if s = -m then 1 else 0 := by
  have plain (s) : HasOrder (fun z => Gammaℝ (z + m)) s (gammaOrder s m) := by
    obtain ⟨-, D, o, e⟩ := Reduced.gamma s m
    obtain rfl : D = 0 := Finsupp.ext fun p => ((e p).and (hasOrder_gamma p.2 m s)).exists.elim fun _ h => WithTop.coe_injective (h.1.eq.symm.trans h.2.eq)
    simpa using o
  have lin : HasOrder (fun z => (z + m) / 2 / Real.pi) s (if s = -m then 1 else 0) := by
    split_ifs with h
    exacts [.one (by fun_prop) (by simp [h]) (by simp), .zero (by fun_prop) (by simpa [add_eq_zero_iff_eq_neg])]
  refine WithTop.coe_injective ((plain _).eq.symm.trans (.trans ?_ ((plain s).mul lin).eq))
  rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  refine meromorphicOrderAt_congr (((eventually_cofinite_ne (-m)).filter_mono (nhdsNE_le_cofinite s)).mono fun z n => ?_)
  simp only [Function.comp, add_right_comm z 2, Gammaℝ_add_two (mt add_eq_zero_iff_eq_neg.1 n), mul_div_assoc]

def poleOrder (s : ℂ) (τ : ℝ) : ℤ := (if s = τ * I then 1 else 0) + if s = τ * I + 1 then 1 else 0

theorem exists_reduced (h : Completion α μ) (S : Finset Nat.Primes) (n : s.re ≠ 1 / 2) :
    ∃ f, Reduced f s (-((h.poles.map (poleOrder s)).sum + (μ.map (gammaOrder s)).sum)) ∧
      ∀ z : ℂ, 1 < z.re → HasProd (fun p => if p ∈ S then 1 else ((α p).map fun x => (1 - x * (p : ℂ) ^ (-z))⁻¹).prod) (f z) := by
  have q : (h.Q : ℂ) ≠ 0 := mod_cast h.Q_pos.ne'
  have r := (Reduced.of_entire (s := s) h.entire fun z e k => n (e ▸ h.riemann z k)).mul <| .inv <|
    ((((Reduced.prod h.poles fun τ => (Reduced.linear (τ * I) s).mul (.linear (τ * I + 1) s)).mul
    (.of_entire (differentiable_id.const_cpow (.inl q)) (by simp [h.Q_pos.ne']))).mul (.prod μ (.gamma s))).mul
    (.prod h.extra fun e => (Reduced.euler e.1 e.2.1 s).zpow e.2.2)).mul (.prod S.1 fun p => .prod (α p) fun x => (Reduced.euler p x s).inv)
  refine ⟨_, (congrArg _ (by simp +unfoldPartialApp [poleOrder])).mp r, fun z l => ?_⟩
  obtain ⟨P, p, e⟩ := h.hasProd z l
  have ne : h.Ξ z ≠ 0 := fun k => by linarith [h.riemann z k]
  rw [e] at ne
  convert p.congr_cofinite₀ (s := S) (g := fun p => if p ∈ S then 1 else ((α p).map fun x => (1 - x * (p : ℂ) ^ (-z))⁻¹).prod)
    (fun q _ k => right_ne_zero_of_mul ne (p.unique (hasProd_zero_of_exists_eq_zero ⟨q, k⟩))) (by simp +contextual) using 1
  simp only [e, ← sub_sub, id, ← div_eq_mul_inv]
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul ne), Finset.prod_eq_one (by simp +contextual), mul_one_div]; rfl

theorem sum_ite {ι : Type} [DecidableEq ι] (t : Multiset ι) (i : ι) : (t.map fun j => if i = j then 1 else 0).sum = (t.count i : ℤ) := by
  induction t using Multiset.induction <;> simp [*, Multiset.count_cons, add_comm]

theorem poles_eq (h : Completion α μ) (h' : Completion α' μ') (e : α =ᶠ[cofinite] α') (l : ∀ m ∈ μ, 0 ≤ m.re) (l' : ∀ m ∈ μ', 0 ≤ m.re) :
    h.poles = h'.poles ∧ μ = μ' := by
  have key (s : ℂ) (n : s.re ≠ 1 / 2) :
      (h.poles.map (poleOrder s)).sum + (μ.map (gammaOrder s)).sum = (h'.poles.map (poleOrder s)).sum + (μ'.map (gammaOrder s)).sum := by
    obtain ⟨f, r, p⟩ := h.exists_reduced (eventually_cofinite.1 e).toFinset n
    obtain ⟨f', r', p'⟩ := h'.exists_reduced (eventually_cofinite.1 e).toFinset n
    exact neg_injective (r.unique r' fun z l => (p z l).unique ((p' z l).congr_fun fun p => by by_cases e : α p = α' p <;> simp [e]))
  have zero {μ : Multiset ℂ} (l : ∀ m ∈ μ, 0 ≤ m.re) {s : ℂ} (p : 0 < s.re) : (μ.map (gammaOrder s)).sum = 0 :=
    Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun m k => gammaOrder_eq_zero (l m k) p)
  have poles : h.poles = h'.poles := Multiset.ext' fun τ => by
    have := key (τ * I + 1) (by norm_num)
    rw [zero l (by simp), zero l' (by simp)] at this
    simpa +unfoldPartialApp [poleOrder, Complex.ext_iff, sum_ite] using this
  have gamma (s) : (μ.map (gammaOrder s)).sum = (μ'.map (gammaOrder s)).sum := by
    by_cases p : 0 < s.re
    · rw [zero l p, zero l' p]
    · simpa [poles] using key s fun _ => p (by linarith)
  exact ⟨poles, Multiset.ext' fun m => by simpa [gammaOrder_add_two, Multiset.sum_map_add, gamma (-m), sum_ite] using gamma (-m + 2)⟩

end FiniteCoverTheory.Completion
