import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.CyclicAction
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Pointwise Topology
namespace ArtinAllFields.Kron.EulerLocalisation
open Finset
variable {N V B X : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup B] [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] {p n : ℕ} [hp : Fact p.Prime] {W : AddSubgroup X} {U U' : Set X}

theorem sum_free {Y : Type} {f : Y → Y} (per : f^[p] = id) {a : Y → B} (h : ∀ y, ∑ i ∈ range p, a (f^[i] y) = 0) (s : Finset Y)
    (st : ∀ y ∈ s, f y ∈ s ∧ f y ≠ y) : ∑ y ∈ s, a y = 0 := by
  induction s using Finset.strongInduction with | H s ih => ?_
  obtain rfl | ⟨y, hy⟩ := s.eq_empty_or_nonempty
  · rfl
  have pp : Function.IsPeriodicPt f p y := congrFun per y
  have mem : ∀ i, f^[i] y ∈ (range p).image (f^[·] y) := fun i =>
    mem_image.2 ⟨i % p, mem_range.2 (Nat.mod_lt _ hp.out.pos), pp.iterate_mod_apply i⟩
  have sub : (range p).image (f^[·] y) ⊆ s := image_subset_iff.2 fun i _ =>
    Set.MapsTo.iterate (s := (s : Set Y)) (fun z hz => (st z hz).1) i hy
  rw [← sum_sdiff sub, sum_image, h, ih _ (sdiff_ssubset sub ⟨_, mem 0⟩), add_zero]
  · intro z hz
    rw [mem_sdiff] at hz ⊢
    refine ⟨⟨(st z hz.1).1, fun k => hz.2 ?_⟩, (st z hz.1).2⟩
    obtain ⟨i, -, e⟩ := mem_image.1 k
    have := mem (p.pred + i)
    rwa [Function.iterate_add_apply, e, ← Function.iterate_succ_apply, Nat.succ_pred hp.out.ne_zero, per] at this
  · rw [coe_range, ← Function.minimalPeriod_eq_prime pp (st y hy).2]
    exact Function.iterate_injOn_Iio_minimalPeriod

def coset (y : X ⧸ W) : Set X := {x | (x : X ⧸ W) = y}

theorem coset_neg (a : X) : coset (-(a : X ⧸ W)) = (a + ·) ⁻¹' W := by
  ext x
  rw [coset, Set.mem_setOf, eq_comm, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq, neg_neg]; rfl

theorem test_preimage (t : IsTest .univ U) (e : X ≃ₜ X) : IsTest .univ (e ⁻¹' U) :=
  ⟨e.isCompact_preimage.2 t.1, t.2.preimage e.continuous, Set.subset_univ _⟩

theorem test_coset (t : IsTest .univ (W : Set X)) (y : X ⧸ W) : IsTest .univ (coset y) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (-y)
  rw [← neg_neg y, ← ha, coset_neg]; exact test_preimage t (.addLeft a)

theorem exists_cosets (t : IsTest .univ (W : Set X)) (u : IsTest .univ U) (st : W ≤ AddAction.stabilizer X U) :
    ∃ s : Finset (X ⧸ W), ∀ x : X, x ∈ U ↔ (x : X ⧸ W) ∈ s := by
  have := QuotientAddGroup.discreteTopology t.2
  refine ⟨(u.1.image (QuotientAddGroup.continuous_mk (N := W))).finite_of_discrete.toFinset, fun x => ?_⟩
  rw [Set.Finite.mem_toFinset]
  refine ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, e⟩ => ?_⟩
  simpa using (AddAction.mem_stabilizer_set.1 (st (QuotientAddGroup.eq_iff_sub_mem.1 e.symm)) y).2 hy

theorem sum_cosets {m : Set X → B} (d : IsDist .univ m) (t : IsTest .univ (W : Set X)) {s : Finset (X ⧸ W)}
    (h : ∀ x : X, x ∈ U ↔ (x : X ⧸ W) ∈ s) : IsTest .univ U ∧ m U = ∑ y ∈ s, m (coset y) := by
  obtain rfl : U = ⋃ y ∈ s, coset y := by ext; simp [coset, h]
  exact ⟨.biUnion fun y _ => test_coset t y, d.biUnion (fun y _ => test_coset t y) fun y _ z _ ne =>
    Set.disjoint_left.2 fun x a b => ne (Eq.trans (Eq.symm a) b)⟩

structure IsLoc (R : Turn N V p) (n : ℕ) (π : N →+ X) (ρ : X →+ X) (c : Set X → List V → B) : Prop where
  char : ∀ b : B, p • b = 0
  odd : p ≠ 2
  cont : Continuous ρ
  per : ρ^[p] = id
  free : ∀ x, ρ x = x → x = 0
  semi : ∀ t, π (R.σ t) = ρ (π t)
  tors : ∀ O ∈ 𝓝 (0 : X), ∀ x, ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ O
  small : ∀ O ∈ 𝓝 (0 : X), ∃ W : AddSubgroup X, IsTest O W ∧ (∀ x, ρ x ∈ W ↔ x ∈ W) ∧
    (W.comap π).relIndex ((W.comap π).comap (nsmulAddMonoidHom p)) = p ^ n
  dist : IsDist .univ c
  closed : ∀ U, IsTest .univ U → D (c U) = 0
  trans : ∀ t U, IsTest .univ U → T t (c U) = c ((π t + ·) ⁻¹' U)
  rot : ∀ U, IsTest .univ U → pull R.g (c (ρ ⁻¹' U)) = c U

theorem stab_mem (u : IsTest .univ U) : (AddAction.stabilizer X U : Set X) ∈ 𝓝 0 := by
  obtain ⟨O, hO, h⟩ := compact_open_separated_add_left u.1 u.2 subset_rfl
  filter_upwards [hO, neg_mem_nhds_zero X hO] with a h1 h2
  exact AddAction.mem_stabilizer_set.2 fun x => ⟨fun k => by simpa using h (Set.add_mem_add (a := -a) h2 k), fun k => h (Set.add_mem_add h1 k)⟩

namespace IsLoc
variable {R : Turn N V p} {π : N →+ X} {ρ : X →+ X} {c : Set X → List V → B} (h : IsLoc R n π ρ c)
include h

theorem e_eq_zero (u : IsTest .univ U) (z : 0 ∉ U) (st : ∀ x ∈ U, ρ x ∈ U) (k) : R.e k (c U) = 0 := by
  obtain ⟨W, t, s, -⟩ := h.small _ (Filter.inter_mem (stab_mem u) ((u.1.image (h.cont.sub continuous_id)).isClosed.compl_mem_nhds
    fun ⟨x, hx, e⟩ => z (h.free x (sub_eq_zero.1 e) ▸ hx)))
  obtain ⟨S, hS⟩ := exists_cosets t.univ u fun x hx => (t.sub hx).1
  rw [(sum_cosets h.dist t.univ hS).2, map_sum]
  let f := QuotientAddGroup.map W W ρ fun x => (s x).2
  have sc : Function.Semiconj QuotientAddGroup.mk ρ f := fun _ => rfl
  have rot : ∀ y, pull R.g (c (coset y)) = c (coset (f y)) := fun y => by
    rw [← h.rot _ (test_coset t.univ (f y))]
    congr 2; ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    simp only [coset, Set.mem_preimage, Set.mem_setOf, ← sc y, QuotientAddGroup.eq_iff_sub_mem, ← map_sub, s]
  refine sum_free (p := p) (f := f) (funext fun y => ?_) (fun y => ?_) S fun y hy => ?_
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [← sc.iterate_right p y, h.per]; rfl
  · have it : ∀ i, pull R.g^[i] (c (coset y)) = c (coset (f^[i] y)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pull_succ, ih, rot, Function.iterate_succ_apply']
    simpa only [nrm_apply, map_sum, it, map_zero] using
      R.zig h.char (α := c (coset y)) (β := 0) (by simpa using h.closed _ (test_coset t.univ y)) k
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [← hS] at hy
    rw [← sc y]
    exact ⟨(hS _).1 (st y hy), fun e => (t.sub (QuotientAddGroup.eq_iff_sub_mem.1 e)).2 ⟨y, hy, rfl⟩⟩

theorem e_congr (u : IsTest .univ U) (u' : IsTest .univ U') (z : 0 ∈ U) (z' : 0 ∈ U') (st : ∀ x, ρ x ∈ U ↔ x ∈ U)
    (st' : ∀ x, ρ x ∈ U' ↔ x ∈ U') (k) : R.e k (c U) = R.e k (c U') := by
  rw [← h.dist.inter_add_diff u u'.isClopen, ← h.dist.inter_add_diff u' u.isClopen, map_add, map_add, Set.inter_comm,
    h.e_eq_zero (u.diff u'.isClopen) (fun k => k.2 z') (by simp +contextual [st, st']),
    h.e_eq_zero (u'.diff u.isClopen) (fun k => k.2 z) (by simp +contextual [st, st'])]

theorem mem_Z (t : IsTest .univ (W : Set X)) : c W ∈ Z V B (W.comap π) :=
  ⟨h.closed _ t, fun l hl => by rw [h.trans _ _ t]; congr 1; ext x; exact W.add_mem_cancel_left hl⟩

theorem exists_cube (u : IsTest .univ U) (z : 0 ∈ U) (st : ∀ x, ρ x ∈ U ↔ x ∈ U) {O : Set X} (hO : O ∈ 𝓝 0) (v : V) :
    ∃ (W : AddSubgroup X) (us : List N), IsTest O W ∧ us.length = n ∧ Spans p (W.comap π) us ∧
      AddSubgroup.zmultiples (ω v us (c W)) = .zmultiples (R.e (n / 2) (c U)) := by
  obtain ⟨W, t, s, idx⟩ := h.small O hO
  obtain ⟨r, hr⟩ := hp.out.odd_of_ne_two h.odd
  have inv : pull R.g (c W) = c W := by simpa only [show ρ ⁻¹' W = W from Set.ext s] using h.rot _ t.univ
  obtain ⟨us, k⟩ := Turn.localise (R := R) (L := W.comap π) hr h.char (fun l hl => by rwa [AddSubgroup.mem_comap, h.semi, s])
    ⟨h.mem_Z t.univ, inv⟩ (fun x hx nx k => by
      rw [h.trans _ _ t.univ]
      refine h.e_eq_zero (U := (π x + ·) ⁻¹' W) (test_preimage t.univ (.addLeft _)) (by simpa using nx) (fun y hy => ?_) k
      have := W.sub_mem ((s (π x + y)).2 hy) (show π (R.σ x - x) ∈ W from hx)
      rwa [map_sub, map_add, h.semi, add_sub_sub_cancel, add_comm] at this) idx v
  exact ⟨W, us, t, by rwa [h.e_congr u t.univ z W.zero_mem st s]⟩

theorem enlarge (t : IsTest .univ (W : Set X)) {H : AddSubgroup B} {v : V}
    (good : ∀ us : List N, (∀ u ∈ us, π u ∈ W) → us.length = n → ω v us (c W) ∈ H) (ts : List N) :
    ∃ W' : AddSubgroup X, IsTest .univ (W' : Set X) ∧ W ≤ W' ∧ (∀ t ∈ ts, π t ∈ W') ∧
      (∀ G : AddSubgroup N, (∀ t ∈ ts, t ∈ G) → W' ≤ W ⊔ G.map π) ∧
      ∀ us : List N, (∀ u ∈ us, π u ∈ W) → ts.length + us.length = n → ω v (ts ++ us) (c W') ∈ H := by
  induction ts with
  | nil => exact ⟨W, t, le_rfl, by simp, fun _ _ => le_sup_left, by simpa using good⟩
  | cons a ts ih =>
    obtain ⟨W', t', le, mem, gen, good⟩ := ih
    obtain ⟨m, m0, hm⟩ := h.tors _ (t'.2.mem_nhds W'.zero_mem) (π a)
    have fin : IsOfFinAddOrder (-(π a : X ⧸ W')) :=
      (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, by omega, (QuotientAddGroup.eq_zero_iff (m • π a)).2 hm⟩ : IsOfFinAddOrder (π a : X ⧸ W')).neg
    have eq : W' ⊔ .zmultiples (π a) = (AddSubgroup.zmultiples (-(π a : X ⧸ W'))).comap (QuotientAddGroup.mk' W') := by
      rw [← QuotientAddGroup.comap_map_mk', AddMonoidHom.map_zmultiples, AddSubgroup.zmultiples_neg]; rfl
    obtain ⟨t'', sum⟩ := sum_cosets (U := ((W' ⊔ .zmultiples (π a) : AddSubgroup X) : Set X)) h.dist t' fun x =>
      (SetLike.ext_iff.1 eq x).trans (fin.mem_zmultiples_iff_mem_range_addOrderOf (y := (x : X ⧸ W')))
    rw [sum_image (by rw [coe_range]; exact nsmul_injOn_Iio_addOrderOf), addOrderOf_neg] at sum
    simp only [smul_neg, ← QuotientAddGroup.mk_nsmul, ← map_nsmul, coset_neg, ← h.trans _ _ t'] at sum
    refine ⟨_, t'', le.trans le_sup_left, List.forall_mem_cons.2 ⟨AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _),
      fun t ht => AddSubgroup.mem_sup_left (mem t ht)⟩, fun G hG => ?_, fun us hu len => ?_⟩
    · rw [List.forall_mem_cons] at hG
      exact sup_le (gen G hG.2) (AddSubgroup.zmultiples_le.2 (AddSubgroup.mem_sup_right ⟨a, hG.1, rfl⟩))
    have all : ∀ t ∈ ts ++ us, t ∈ W'.comap π := List.forall_mem_append.2 ⟨mem, fun u k => le (hu u k)⟩
    rw [sum, List.cons_append, ω_cons, ← ω_transfer v (h.mem_Z t') all]
    have hb : π (addOrderOf (π a : X ⧸ W') • a) ∈ W' := by
      rw [map_nsmul, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, addOrderOf_nsmul_eq_zero]
    generalize addOrderOf (π a : X ⧸ W') • a = b at hb
    obtain ⟨G, hG⟩ := exists_edges v (h.mem_Z t') all H
    obtain ⟨w, hw, _, ⟨x, hx, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 (gen G (fun t ht => (hG t).2
      ⟨mem t ht, by rw [omega_iota_eq_zero_of_mem _ _ (List.mem_append_left _ ht)]; exact zero_mem _⟩) hb)
    have k : π (b - x) ∈ W := by rwa [map_sub, ← e, add_sub_cancel_right]
    have := G.add_mem ((hG (b - x)).2 ⟨le k, (ω_perm _ v List.perm_middle H).1
      (good ((b - x) :: us) (List.forall_mem_cons.2 ⟨k, hu⟩) (by simp at len ⊢; omega))⟩) hx
    rw [sub_add_cancel] at this
    exact ((hG b).1 this).2

theorem ω_mem (supp : ∀ U, IsTest .univ U → (∀ t, π t ∉ U) → c U = 0) (u : IsTest .univ U) (z : 0 ∈ U) (st : ∀ x, ρ x ∈ U ↔ x ∈ U)
    (u' : IsTest .univ U') {ts : List N} (len : ts.length = n) (fix : ∀ t ∈ ts, π t +ᵥ U' = U') (v : V) :
    ω v ts (c U') ∈ AddSubgroup.zmultiples (R.e (n / 2) (c U)) := by
  obtain ⟨W, us, t, l, sp, e⟩ := h.exists_cube u z st (stab_mem u') v
  obtain ⟨W', t', -, mem, gen, good⟩ := h.enlarge t.univ (v := v) (fun ws hw k =>
    sp.ω_mem v h.char (h.mem_Z t.univ) hw (k.trans l.symm) (e.le (AddSubgroup.mem_zmultiples _))) ts
  obtain ⟨s, hs⟩ := exists_cosets t' u' ((gen ((AddAction.stabilizer X U').comap π) fix).trans (sup_le t.sub (AddSubgroup.map_comap_le _ _)))
  rw [(sum_cosets h.dist t' hs).2, map_sum]
  refine sum_mem fun y _ => ?_
  by_cases k : ∃ a, π a ∈ coset y
  · obtain ⟨a, rfl⟩ := k
    rw [show (π a : X ⧸ W') = -(π (-a) : X ⧸ W') by simp, coset_neg, ← h.trans _ _ t', ω_T v (h.mem_Z t') mem]
    simpa using good [] (by simp) len
  · rw [supp _ (test_coset t' y) (not_exists.1 k), map_zero]; exact zero_mem _

theorem exists_ω (n0 : n ≠ 0) (u : IsTest .univ U) (z : 0 ∈ U) (st : ∀ x, ρ x ∈ U ↔ x ∈ U) {b : B}
    (hb : b ∈ AddSubgroup.zmultiples (R.e (n / 2) (c U))) (v : V) :
    ∃ (U' : Set X) (ts : List N), IsTest .univ U' ∧ ts.length = n ∧ (∀ t ∈ ts, π t +ᵥ U' = U') ∧ ω v ts (c U') = b := by
  obtain ⟨W, us, t, l, sp, e⟩ := h.exists_cube u z st Filter.univ_mem v
  obtain ⟨k, rfl⟩ := e.ge hb
  obtain _ | ⟨a, us⟩ := us
  · exact (n0 l.symm).elim
  have m := List.forall_mem_cons.1 sp.1
  refine ⟨W, k • a :: us, t, l, fun x hx => ?_, ω_zsmul v (h.mem_Z t) m.2 m.1 k⟩
  exact vadd_coe_set (s := W) ((List.forall_mem_cons (p := (· ∈ W.comap π))).2 ⟨zsmul_mem m.1 k, m.2⟩ x hx)
end IsLoc
end ArtinAllFields.Kron.EulerLocalisation
