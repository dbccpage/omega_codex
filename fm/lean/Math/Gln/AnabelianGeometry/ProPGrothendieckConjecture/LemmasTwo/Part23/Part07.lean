import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Finset Function Topology

@[to_additive fv_shs]
theorem fv_shp {M : Type} [CommMonoid M] {n : ℕ} (g : ℕ → M) (h : g n = g 0) : ∏ i ∈ range n, g (i + 1) = ∏ i ∈ range n, g i := by
  cases n with
  | zero => rfl
  | succ q => rw [prod_range_succ, prod_range_succ' g, h]

variable {p : ℕ} [hp : Fact p.Prime] {X : Type} {T : X → X}
def iterateNormSum (T : X → X) (f : X → ZMod p) (x : X) : ZMod p := ∑ i ∈ range p, f (T^[i] x)

theorem iterateNormSum_apply_invariant (hT : ∀ x, T^[p] x = x) (f : X → ZMod p) (x : X) : iterateNormSum T f (T x) = iterateNormSum T f x :=
  fv_shs (fun i => f (T^[i] x)) (by simp [hT])

theorem invariant_iterate {M : Type} {q : X → M} (h : ∀ x, q (T x) = q x) (i : ℕ) (x : X) : q (T^[i] x) = q x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', h, ih]

theorem iterateNormSum_mul_invariant (f : X → ZMod p) {q : X → ZMod p} (h : ∀ x, q (T x) = q x) (x : X) : iterateNormSum T (fun y => f y * q y) x = iterateNormSum T f x * q x := by
  simp only [iterateNormSum, invariant_iterate h, sum_mul]

variable [TopologicalSpace X]
theorem continuous_iterateNormSum (c : Continuous T) {f : X → ZMod p} (hf : Continuous f) : Continuous (iterateNormSum T f) :=
  continuous_finsetSum _ fun i _ => hf.comp (c.iterate i)

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
variable (p) in
theorem exists_continuous_zmod_separating_finite {x : X} {F : Set X} (hF : F.Finite) (hx : x ∉ F) : ∃ β : X → ZMod p, Continuous β ∧ β x = 1 ∧ ∀ y ∈ F, β y = 0 := by
  obtain ⟨U, c, m, s⟩ := compact_exists_isClopen_in_isOpen hF.isClosed.isOpen_compl hx
  exact ⟨LocallyConstant.charFn (ZMod p) c, LocallyConstant.continuous _, (LocallyConstant.charFn_eq_one _ x c).2 m,
    fun y hy => (LocallyConstant.charFn_eq_zero _ y c).2 fun h => s h hy⟩

theorem exists_iterateNormSum_eq_one_of_free (c : Continuous T) (hT : ∀ x, T^[p] x = x) {A : Set X} (hA : IsCompact A) (fr : ∀ x ∈ A, T x ≠ x) :
    ∃ β : X → ZMod p, Continuous β ∧ ∀ y ∈ A, iterateNormSum T β y = 1 := by
  refine hA.induction_on (p := fun s => ∃ β : X → ZMod p, Continuous β ∧ ∀ y ∈ s, iterateNormSum T β y = 1) ⟨0, continuous_const, by simp⟩
    (fun s t h ⟨β, a, b⟩ => ⟨β, a, fun y m => b y (h m)⟩) ?_ fun x hx => ?_
  · rintro s t ⟨β, a, b⟩ ⟨β', a', b'⟩
    refine ⟨fun y => β y + β' y * (1 - iterateNormSum T β y), a.add (a'.mul (continuous_const.sub (continuous_iterateNormSum c a))), fun y m => ?_⟩
    have e := iterateNormSum_mul_invariant (T := T) β' (q := fun y => 1 - iterateNormSum T β y) (fun x => by rw [iterateNormSum_apply_invariant hT]) y
    have e' : iterateNormSum T (fun y => β y + β' y * (1 - iterateNormSum T β y)) y = iterateNormSum T β y + iterateNormSum T β' y * (1 - iterateNormSum T β y) := by
      rw [← e]; exact sum_add_distrib
    rw [e']
    rcases m with m | m
    · rw [b y m]; ring
    · rw [b' y m]; ring
  · obtain ⟨β, a, b, d⟩ := exists_continuous_zmod_separating_finite p (x := x) ((Set.finite_Ioo 0 p).image fun i => T^[i] x) (by
      rintro ⟨i, ⟨h0, h1⟩, e⟩
      have g := IsPeriodicPt.gcd (f := T) (m := p) (n := i) (hT x) e
      rw [Nat.coprime_of_lt_prime h0.ne' h1 hp.out] at g
      exact fr x hx g)
    refine ⟨{y | iterateNormSum T β y = 1}, mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds ((isOpen_discrete {1}).preimage (continuous_iterateNormSum c a)) ?_), β, a, fun _ m => m⟩
    show iterateNormSum T β x = 1
    rw [iterateNormSum, sum_eq_single_of_mem 0 (mem_range.2 hp.out.pos) fun i m n => d _ ⟨i, ⟨Nat.pos_of_ne_zero n, mem_range.1 m⟩, rfl⟩]
    exact b

variable {E : Type} [TopologicalSpace E] [CompactSpace E] {o t : E → X} (p2 : p ≠ 2) (co : Continuous o) (ct : Continuous t)
  (h1 : ∀ f : X → ZMod p, Continuous f → (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s)
  (h2 : ∀ h : E → ZMod p, Continuous h → ∃ f : X → ZMod p, Continuous f ∧ ∀ e, f (t e) - f (o e) = h e)
  (c : Continuous T) (hT : ∀ x, T^[p] x = x)
  (ad : ∀ e, ∃ e', (o e' = T (o e) ∧ t e' = T (t e)) ∨ (o e' = T (t e) ∧ t e' = T (o e))) (fr : ∀ e, T (o e) = o e → T (t e) ≠ t e)
include p2 co ct h1 h2 c hT ad fr
theorem exists_eq_iterateNormSum_add_const_key {b : X → ZMod p} (cb : Continuous b) {r : ZMod p} (hb : ∀ x, b (T x) = b x + r) : ∃ (b' : X → ZMod p) (s : ZMod p), ∀ x, b x = iterateNormSum T b' x + s := by
  let A : Set (X × X) := Set.range (fun e => (o e, t e)) ∪ Set.range fun e => (t e, o e)
  have it : ∀ (i : ℕ) (z : X × X), (Prod.map T T)^[i] z = (T^[i] z.1, T^[i] z.2) := fun i z => by rw [Prod.map_iterate]; rfl
  have st : ∀ z ∈ A, Prod.map T T z ∈ A := by
    rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩) <;> obtain ⟨e', ⟨u, v⟩ | ⟨u, v⟩⟩ := ad e
    exacts [.inl ⟨e', Prod.ext u v⟩, .inr ⟨e', Prod.ext v u⟩, .inr ⟨e', Prod.ext v u⟩, .inl ⟨e', Prod.ext u v⟩]
  obtain ⟨β, cβ, hβ⟩ := exists_iterateNormSum_eq_one_of_free (p := p) (c.prodMap c) (fun z => by rw [it, hT, hT]) (A := A)
    ((isCompact_range (co.prodMk ct)).union (isCompact_range (ct.prodMk co))) (by
      rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩) h
      exacts [fr e (congrArg Prod.fst h) (congrArg Prod.snd h), fr e (congrArg Prod.snd h) (congrArg Prod.fst h)])
  have n2 : (2 : ZMod p) ≠ 0 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))
  let k : X × X → ZMod p := fun z => (β z + β z.swap) * (2⁻¹ * (b z.2 - b z.1))
  obtain ⟨f, cf, hf⟩ := h2 (fun e => k (o e, t e)) (by simp only [k]; fun_prop)
  have hk : ∀ z ∈ A, f z.2 - f z.1 = k z := by
    rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩)
    · exact hf e
    · have := hf e
      simp only [k, Prod.swap] at this ⊢
      linear_combination -this
  obtain ⟨s, hs⟩ := h1 (fun x => b x - iterateNormSum T f x) (cb.sub (continuous_iterateNormSum c cf)) fun e => by
    have m : (o e, t e) ∈ A := .inl ⟨e, rfl⟩
    have e1 := iterateNormSum_mul_invariant (T := Prod.map T T) (fun z => β z + β z.swap) (q := fun z => 2⁻¹ * (b z.2 - b z.1)) (fun z => by simp [hb]) (o e, t e)
    have e2 : iterateNormSum (Prod.map T T) (fun z => β z + β z.swap) (o e, t e) = 1 + 1 := by
      have u := hβ _ m
      have v := hβ _ (.inr ⟨e, rfl⟩)
      simp only [iterateNormSum, it, Prod.swap, sum_add_distrib] at u v ⊢
      rw [u, v]
    have e3 : iterateNormSum T f (t e) - iterateNormSum T f (o e) = iterateNormSum (Prod.map T T) k (o e, t e) := by
      rw [iterateNormSum, iterateNormSum, iterateNormSum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [← hk _ (Set.MapsTo.iterate st i m), it]
    have e4 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ n2
    rw [e2] at e1
    have e5 := e3.trans e1
    simp only at e5
    linear_combination -e5 - (b (t e) - b (o e)) * e4
  exact ⟨f, s, fun x => by rw [← hs x]; ring⟩

theorem existsUnique_fixed_vertex_of_order_p (x₀ : X) : ∃! x, T x = x := by
  refine existsUnique_of_exists_of_unique (by_contra fun no => ?_) fun x y hx hy => by_contra fun ne => ?_
  · obtain ⟨β, cβ, hβ⟩ := exists_iterateNormSum_eq_one_of_free (p := p) c hT isCompact_univ fun x _ h => no ⟨x, h⟩
    have hm : ∀ x, ∑ i ∈ range p, (i : ZMod p) * β (T^[i] (T x)) = ∑ i ∈ range p, (i : ZMod p) * β (T^[i] x) + -1 := fun x => by
      rw [← fv_shs (fun i => (i : ZMod p) * β (T^[i] x)) (by simp), ← hβ (T x) trivial, iterateNormSum, ← sub_eq_add_neg, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [iterate_succ_apply]; push_cast; ring
    obtain ⟨b', s, h⟩ := exists_eq_iterateNormSum_add_const_key p2 co ct h1 h2 c hT ad fr (b := fun x => ∑ i ∈ range p, (i : ZMod p) * β (T^[i] x))
      (continuous_finsetSum _ fun i _ => continuous_const.mul (cβ.comp (c.iterate i))) hm
    have e := hm x₀
    rw [h (T x₀), h x₀, iterateNormSum_apply_invariant hT] at e
    simp at e
  · obtain ⟨β, cβ, a, d⟩ := exists_continuous_zmod_separating_finite p (x := x) (Set.finite_singleton y) ne
    obtain ⟨b', s, h⟩ := exists_eq_iterateNormSum_add_const_key p2 co ct h1 h2 c hT ad fr (b := fun x => ∏ i ∈ range p, β (T^[i] x)) (r := 0)
      (continuous_finsetProd _ fun i _ => cβ.comp (c.iterate i)) fun z => (fv_shp (fun i => β (T^[i] z)) (by simp [hT])).trans (add_zero _).symm
    have u := h x
    have v := h y
    simp [iterateNormSum, iterate_fixed hx, iterate_fixed hy, a, d y rfl, hp.out.ne_zero] at u v
    exact one_ne_zero (u.trans v.symm)
end ProPGrothendieck.MotivicMarkedExtensions.W
