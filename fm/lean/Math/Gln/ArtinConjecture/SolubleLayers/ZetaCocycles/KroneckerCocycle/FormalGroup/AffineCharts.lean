import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.Taylor
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscFormalGroup
set_option linter.unusedSectionVars false
variable {J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {L L' : Submodule ℤ (J → ℂ)} {L₁ : Submodule ℤ (J' → ℂ)} {H : Matrix J J ℂ} {θ F G : (J → ℂ) → ℂ} {x y : J → ℂ} {δ : ℂ}
  [Gd ι L] {c : Chart ι L} {α : Type} [Fintype α] {s : J → (J → ℂ) → ℂ}

def fns (c : Chart ι L) : Subalgebra (complexPadicIntegers ι) ((J → ℂ) → ℂ) where
  carrier := {G | c.IsFn G}
  mul_mem' := Chart.IsFn.mul
  add_mem' := Chart.IsFn.add
  algebraMap_mem' a := c.isFn_const a.2

theorem isFn_sub_const (h : c.IsFn G) (k : ‖ι δ‖ ≤ 1) : c.IsFn fun z => G z - δ := (fns c).sub_mem h (c.isFn_const k)

theorem fn_close (h : c.IsFn G) (hx : x ∈ c.tube) (hy : y ∈ conn ι L) : ‖ι (G (x + y) - G x)‖ < 1 := by
  simpa [c.tube_subset_gen hx, c.tube_subset_gen (add_tube hx hy)] using (at_ind h hx).close hy

theorem fn_comp [Gd ι L₁] (d : Den c G) (c' : Chart ι L₁) (A : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hA : ∀ l ∈ L₁, A l ∈ L) (g : ∀ z ∈ c'.gen, A z ∈ c.gen)
    (t : ∀ z ∈ c'.tube, A z ∈ c.tube) : c'.IsFn fun z => G (A z) := by
  obtain ⟨A, rfl⟩ := toLin'.surjective A
  simp only [toLin'_apply] at *
  refine (facts ι L₁).fn c' ⟨_, ⟨c'.pol.lat, ?_, fun a ha b hb => ?_⟩, _, (c'.int.mul (c.int.comp A hA)).1, _, (c'.int.mul (IsInt.comp d A hA)).1,
    fun z hz => ⟨mul_ne_zero hz (g z hz), eq_div_of_mul_eq (mul_ne_zero hz (g z hz)) (mul_left_comm _ _ _)⟩⟩ fun z hz => d.isFn.norm_le (t z hz)
  · exact c'.pol.pos.add_posSemidef (c.pol.pos.posSemidef.mul_mul_conjTranspose_same _)
  · obtain ⟨m, e⟩ := c'.pol.even a ha b hb
    obtain ⟨m', e'⟩ := c.pol.even _ (hA a ha) _ (hA b hb)
    exact ⟨m + m', by simp [e, e', mul_add]⟩

theorem isFn_nullstellensatz {f : α → (J → ℂ) → ℂ} (h : ∀ i, c.IsFn (f i)) (hδ : ‖ι δ‖ ≤ 1) (g : ∀ z ∈ c.gen, ∃ i, f i z ≠ 0)
    (t : 1 ≤ ‖ι δ‖ → ∀ z ∈ c.tube, ∃ i, ‖ι (f i z)‖ = 1) : ∃ (m : ℕ) (g : α → _), (∀ i, c.IsFn (g i)) ∧ ∀ z ∈ c.gen, ∑ i, g i z * f i z = δ ^ m := by
  classical
  choose k d using fun i => exists_den (h i)
  obtain ⟨m, S, a, int, e⟩ := (facts ι L).nss (den_const c hδ).chart (fun i => (d i).chart)
    (fun z hz => by rw [Den.mem_gen] at hz; simpa [Den.mem_gen, hz] using g z hz.2) fun z hz => by
      have e : ‖ι (δ * normalisedValue c.H c.θ z)‖ = 1 := by simpa only [Den.chart, normalizedValue_fun_mul] using hz.2
      have m : z ∈ c.tube := ⟨hz.1, (c.int.le z hz.1).antisymm (e.ge.trans (mul_le hδ))⟩
      exact mem_iUnion.2 ((t (by simpa [m.2] using e.ge) z m).imp fun i => (d i).mem_tube (by simpa))
  refine ⟨m, fun i z => if i ∈ S then a i z * (cpow c (k i)).θ z / c.θ z ^ m else 0, fun i => ?_, fun z (hz : c.θ z ≠ 0) => ?_⟩
  · dsimp only; split_ifs
    · exact ⟨m, a i * (cpow c (k i)).θ, by simpa only [Den.chart, sub_add_cancel] using (int i).mul (cpow c (k i)).int, fun _ _ => rfl⟩
    · exact c.isFn_const (by simp)
  have := congrFun e z
  simp [Den.chart, mul_pow] at this
  simp [div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc, mul_comm _ (f _ z), ← this, hz, mul_left_comm (f _ z), ← mul_div_assoc]

theorem exists_common {f : α → (J → ℂ) → ℂ} (h : ∀ i, At ι L 0 (f i)) (b : Chart ι L) (b0 : 0 ∈ b.tube) :
    ∃ c : Chart ι L, 0 ∈ c.tube ∧ c.gen ⊆ b.gen ∧ c.tube ⊆ b.tube ∧ ∀ i ∈ Finset.univ, Den c (f i) := by
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨b, by simpa⟩
  | cons i S n ih =>
    obtain ⟨c, c0, g, t, d⟩ := ih
    obtain ⟨c', c0', d'⟩ := (h i).2
    exact ⟨c.mul c', by simp [c0, c0'], .trans (by simp) g, .trans (by simp) t, (Finset.forall_mem_cons _ _).2 ⟨d'.right c, fun i hi => (d i hi).left c'⟩⟩

namespace Coords
variable (h : Coords ι L s)
include h

theorem exists_chart : ∃ c : Chart ι L, 0 ∈ c.tube ∧ (∀ a, Den c (s a)) ∧ (∀ z ∈ c.gen, (∀ a, s a z = 0) → z ∈ L) ∧
    ∀ z ∈ c.tube, (∀ a, ‖ι (s a z)‖ < 1) → z ∈ conn ι L := by
  have T := par ι L
  obtain ⟨u, au, u0, k⟩ := h.nakayama
  have u1 : ‖ι (u 0)‖ = 1 := by simp [u0]
  choose g hg e using fun a => k (T.reg a)
  obtain ⟨b, b0, disc⟩ := T.disc
  obtain ⟨b', b0', du⟩ := au.2
  obtain ⟨c, c0, gen, tube, d⟩ := exists_common (f := Sum.elim s fun (a : J × J) z => (u z)⁻¹ * g a.1 a.2 z)
    (Sum.forall.2 ⟨h.reg, fun _ => (au.inv u1).mul (hg _ _)⟩) (b.mul du.chart) (by simp [b0, du.mem_tube b0' u1])
  rw [Chart.gen_mul] at gen; rw [Chart.tube_mul] at tube
  have e a {z} (hz : z ∈ c.gen) : T.t a z = ∑ b, (u z)⁻¹ * g a b z * s b z := by
    simp [mul_assoc, ← Finset.mul_sum, ← e, T.zero, (du.mem_gen.1 (gen hz).2).1]
  refine ⟨c, c0, fun a => d (.inl a) (by simp), fun z hz k => T.zeros z (by simp [e _ hz, k]), fun z hz k => disc z (tube hz).1 fun a => ?_⟩
  rw [e a (c.tube_subset_gen hz)]
  exact sum_lt fun b _ => (mul_le ((d (.inr (a, b)) (by simp)).isFn.norm_le hz)).trans_lt (k b)

theorem onto (c0 : 0 ∈ c.tube) (fn : ∀ a, c.IsFn (s a)) (u : J → ℂ) (hu : ∀ a, ‖ι (u a)‖ < 1) : ∃ z ∈ c.gen, ∀ a, s a z = u a := by
  by_contra! n
  obtain ⟨m, g, hg, e⟩ := isFn_nullstellensatz (fun a => isFn_sub_const (fn a) (hu a).le) norm_p.le (by simpa [sub_eq_zero] using n) fun l => (norm_p.not_ge l).elim
  have null (f : stalk ι L) (K : ℕ) (z : ∀ z ∈ c.gen, f.1 z = 0) : f ∈ aug ι L ^ K := by
    convert Ideal.mul_mem_left _ f (Ideal.pow_mem_pow (neg_mem (sub_aug (at_ind (fns c).one_mem c0).el)) K) using 1
    ext y; by_cases hy : y ∈ c.gen <;> simp [hy, z, c.tube_subset_gen c0]
  exact pow_ne_zero m (p_ne (p := p)) (h.eq_zero (u := fun a => ⟨u a, (hu a).le⟩) (c := p ^ m) hu (fun a => (at_ind (hg a) c0).el)
    fun K => null _ K fun z hz => by simp [hz, e z hz])

theorem fn_span (c0 : 0 ∈ c.tube) (fn : ∀ a, c.IsFn (s a)) (zeros : ∀ z ∈ c.gen, (∀ a, s a z = 0) → z ∈ L)
    (disc : ∀ z ∈ c.tube, (∀ a, ‖ι (s a z)‖ < 1) → z ∈ conn ι L) (G) (hG : c.IsFn G) :
    ∃ g : J → _, (∀ a, c.IsFn (g a)) ∧ ∀ z ∈ c.gen, G z = G 0 + ∑ a, g a z * s a z := by
  obtain ⟨u, au, u0, k⟩ := h.nakayama
  obtain ⟨g, hg, e⟩ := k (at_ind hG c0)
  obtain ⟨v, v1, hv⟩ : ∃ v : (J → ℂ) → ℂ, ‖ι (v 0)‖ = 1 ∧ ∀ i : Option J, c.IsFn (v * i.elim u g) := by
    choose v _ a b d using fun i : Option J => At.denom (G := i.elim u g) (by cases i; exacts [au, hg _]) c0
    refine ⟨∏ i, v i, by simp [b], fun i => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (fns c).mul_mem (prod_mem fun i _ => a i) (d i)
  have one {z} (hz : z ∈ conn ι L) : ‖ι (v z * u z)‖ = 1 := unit_of_sub (by simpa [u0] using fn_close (hv none) c0 hz) v1
  obtain ⟨m, w, hw, eq⟩ := isFn_nullstellensatz (c := c) (δ := 1) (f := (Option.elim · (v * u) s)) (Option.forall.2 ⟨hv none, fn⟩) (by simp)
    (fun z hz => not_forall.1 fun n => ne_of_norm (one (le_conn (zeros z hz fun a => n (some a)))) (n none))
    fun _ z hz => not_forall_not.1 fun n => n none (one (disc z hz fun a => ((fn a).norm_le hz).lt_of_ne (n (some a))))
  refine ⟨_, fun a => ((hw none).mul (hv (some a))).add ((isFn_sub_const hG (hG.norm_le c0)).mul (hw (some a))), fun z hz => ?_⟩
  have := eq z hz
  simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e, hz, c.tube_subset_gen c0] at this ⊢
  linear_combination (G 0 - G z) * this
end Coords

theorem ev_int (h : IsPol L H) (hθ : θ ∈ theta L H) : ∀ᶠ m : ℕ in atTop, ∀ x ∈ tors L, ‖ι (normalisedValue H ((p : ℂ) ^ m • θ) x)‖ < 1 := by
  obtain ⟨y, -, k⟩ := (facts ι L).max h hθ
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p (ι := ι))).mul_const ‖ι (normalisedValue H θ y)‖).eventually_lt_const (u := 1) (by simp)] with m l x hx
  rw [normalisedValue_smul, map_mul, norm_mul, map_pow, norm_pow]
  exact lt_of_le_of_lt (by grw [k x hx]) l

theorem exists_big {A : Finset (J → ℂ)} (t : ↑A ⊆ tors L) (S : Finset (J → ℂ)) : ∃ c : Chart ι L, ↑A ⊆ c.tube ∧ ∀ z ∈ S, z ∈ c.gen := by
  induction S using Finset.cons_induction with
  | empty =>
    obtain ⟨c, -⟩ := (facts ι L).params
    obtain ⟨_, c, -, h⟩ := (facts ι L).unit c.pol A.finite_toSet t
    exact ⟨c, h, by simp⟩
  | cons z S n ih =>
    obtain ⟨c, a, g⟩ := ih
    obtain ⟨θ, hθ, ne⟩ := c.pol.exists_ne_zero z
    have : ∀ y ∈ Finset.cons z S n, ∀ᶠ m : ℕ in atTop, c.θ y + p ^ m * θ y ≠ 0 := fun y hy => by
      by_cases e : θ y = 0
      · exact .of_forall fun _ => by rw [e, mul_zero, add_zero]; exact g y ((Finset.mem_cons.1 hy).resolve_left fun k => ne (k ▸ e))
      rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
      exact Subsingleton.finite fun i hi j hj => Nat.pow_right_injective (Fact.out : p.Prime).two_le
        (by exact_mod_cast mul_right_cancel₀ e (add_left_cancel ((of_not_not hi).trans (of_not_not hj).symm)))
    obtain ⟨m, l, k⟩ := ((ev_int (ι := ι) c.pol hθ).and ((eventually_all_finset _).2 this)).exists
    exact ⟨⟨_, _, c.pol, c.int.add ⟨Submodule.smul_mem _ _ hθ, fun x hx => (l x hx).le⟩⟩,
      fun x hx => ⟨t hx, unit_of_sub (by simpa only [normalizedValue_add_apply, add_sub_cancel_left] using l x (t hx)) (a hx).2⟩, k⟩

theorem exists_avoid (A B S : Finset (J → ℂ)) (t : ↑(A ∪ B) ⊆ tors L) (hA : ∀ a ∈ A, ∀ b ∈ B, a - b ∉ conn ι L) (hS : ∀ z ∈ S, ∀ b ∈ B, z - b ∉ L) :
    ∃ c : Chart ι L, (∀ a ∈ A, a ∈ c.tube) ∧ (∀ z ∈ S, z ∈ c.gen) ∧ ∀ b ∈ B, b ∉ c.gen := by
  obtain ⟨c, tb, g⟩ := exists_big (ι := ι) t S
  rw [Finset.coe_union, union_subset_iff] at tb
  let ev (z : J → ℂ) : fns c →+* ℂ := (Pi.evalRingHom _ z).comp (fns c).val.toRingHom
  let P : A ⊕ S → Ideal (fns c) := Sum.elim (fun a => (small ι).comap ((ev a).codRestrict (complexPadicIntegers ι) fun f => Chart.IsFn.norm_le f.2 (tb.1 a.2))) fun z => RingHom.ker (ev z)
  have pr : ∀ i, (P i).IsPrime := Sum.forall.2 ⟨fun _ => Ideal.comap_isPrime _ _, fun _ => RingHom.ker_isPrime _⟩
  obtain ⟨f, z, n⟩ : ∃ f ∈ B.inf fun b => RingHom.ker (ev b), ∀ i, f ∉ P i := by
    by_contra! n
    obtain ⟨o, -⟩ := n 0 (zero_mem _)
    obtain ⟨i, -, le⟩ := (Ideal.subset_union_prime (s := .univ) (I := B.inf fun b => RingHom.ker (ev b)) o o fun i _ _ _ => pr i).1
      fun f hf => (n f hf).elim fun i h => mem_iUnion₂.2 ⟨i, by simp, h⟩
    obtain ⟨b, hb, le⟩ := (pr i).inf_le'.1 le
    have tb' := tb.2 hb
    obtain ⟨a, ha⟩ | ⟨z, hz⟩ := i
    · have ta := tb.1 ha
      refine hA a ha b hb (sub_mem_comm_iff.1 fun G aG => ?_)
      have aG' := At.move (G := G) (ι := ι) (y := -a) (by simpa) ta.1
      obtain ⟨u, per, fn, u1, k⟩ := aG'.denom ta
      have : ‖ι (u a - u b)‖ < 1 := @le ⟨_, isFn_sub_const fn (fn.norm_le tb')⟩ (sub_self (u b))
      have := (at_of_fn fn tb' per).of_mul (unit_of_sub (by simpa [norm_sub_rev] using this) u1) (at_of_fn k tb' ((at_of_fn fn ta per).mul aG').1) aG'.1
      exact (At.move (G := fun z => G (z + -a)) (y := a) (by simpa) (add_mem_tors tb'.1 (neg_mem_tors ta.1))).of_eq (by simp)
    · obtain ⟨θ, hθ, ne, e⟩ := c.pol.separate (hS z hz b hb)
      obtain ⟨m, l⟩ := (ev_int (ι := ι) (c.pol.nsmul four_ne_zero) hθ).exists
      exact div_ne_zero (mul_ne_zero (pow_ne_zero m (p_ne (p := p))) ne) (pow_ne_zero 4 (g z hz))
        (@le ⟨fun z => p ^ m * θ z / c.θ z ^ 4, 4, _, ⟨Submodule.smul_mem _ _ hθ, fun x hx => (l x hx).le⟩, fun _ _ => rfl⟩ (show _ * θ b / _ = 0 by simp [e]))
  obtain ⟨m, d⟩ := exists_den f.2
  exact ⟨d.chart, fun a ha => d.mem_tube (by simpa using tb.1 ha) (eq_of_le_of_not_lt (Chart.IsFn.norm_le f.2 (tb.1 ha)) (n (.inl ⟨a, ha⟩))),
    fun z hz => d.mem_gen.2 ⟨n (.inr ⟨z, hz⟩), by simpa using g z hz⟩, fun b hb k => (d.mem_gen.1 k).1 (Submodule.mem_finsetInf.1 z b hb)⟩

end ArtinSoluble.Z.K.ResidueDiscFormalGroup
