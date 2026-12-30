import Gln.GaussianModel.FormsAsCovers.HallTheorem.LeibnizWildSplitting
import Gln.GaussianModel.FormsAsCovers.HallTheorem.GeneralOperators
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Defs

namespace FormsAsCovers.Hall

open GaussianFoundations GaussianFoundations.Laurent RamanujanBound Finset Filter Topology

variable {R : Type} [OpField R] {S : Set Site} {ι μ J V : Type} {ε : ℝ}

def wilds {A : Type*} [Ring A] (ρ : R →+* A) : Subring A where
  carrier := {w | {S | w ∈ wild ρ S} ∈ Site.large}
  zero_mem' := Site.large.univ_mem' fun S => (wild ρ S).zero_mem
  one_mem' := Site.large.univ_mem' fun S => (wild ρ S).one_mem
  add_mem' a b := Site.large.mem_of_superset (Site.large.inter_mem a b) fun S h => (wild ρ S).add_mem h.1 h.2
  mul_mem' a b := Site.large.mem_of_superset (Site.large.inter_mem a b) fun S h => (wild ρ S).mul_mem h.1 h.2
  neg_mem' a := Site.large.mem_of_superset a fun S => (wild ρ S).neg_mem

theorem mem_wilds {A : Type*} [Ring A] {ρ : R →+* A} {w} : w ∈ wilds ρ ↔ ∃ S : Set Site, S.Countable ∧ w ∈ wild ρ S :=
  ⟨Site.exists_large, fun ⟨_, c, m⟩ => (Site.eventually_subset c).mono fun _ => wild_mono m⟩

theorem act_mem_wilds {A : Type*} [Ring A] (ρ : R →+* A) (x) : ρ x ∈ wilds ρ := mem_wilds.2 ((exists_lies x).imp fun _ => .imp_right wild_of_lies)

variable (R) in
theorem exists_reduced {I : Type} (l : Filter I) : ∃ (Q : Type) (_ : Ring Q) (π : (I → R) →+* Q), ∀ f, π f = 0 ↔ Tendsto f l (𝓝 0) := by
  let N : TwoSidedIdeal (I → R) := .mk' {f | Tendsto f l (𝓝 0)} tendsto_const_nhds (fun a b => by simpa using! Tendsto.add a b) (fun a => by simpa using! Tendsto.neg a)
    (fun a => squeeze_zero_norm (fun _ => rank_mul_le_right ..) (tendsto_zero_iff_norm_tendsto_zero.1 a))
    fun a => squeeze_zero_norm (fun _ => rank_mul_le_left ..) (tendsto_zero_iff_norm_tendsto_zero.1 a)
  exact ⟨_, _, N.ringCon.mk', fun f => by rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']; exact TwoSidedIdeal.mem_mk' ..⟩

variable [IsHard (lin R)] {N : Lin} [Ranked N] {ρ : R →+* Op N} {φ : Op N} [Finite J] [Finite μ]

theorem hall_commute [Fintype ι] (c : S.Countable) (m : φ ∈ wild ρ S) {z : J → R} (comm : ∀ l, Commute (ρ (z l)) φ) (a b : μ → ι → R) (pos : 0 < ε) :
    ∃ ψ : R, (∀ l, ‖ψ * z l - z l * ψ‖ ≤ ε) ∧ ∀ m, ‖∑ i, ρ (a m i) * φ * ρ (b m i)‖ ≤ ‖∑ i, a m i * ψ * b m i‖ + ε := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (Fintype.card ι + 1)
  obtain ⟨U, T, κ, _, p, q, w, u, t, d, mem, near, comm⟩ := Leibniz.splits_op (ρ := ρ.comp (ofOp R).toRingHom) (φ := φ) (y := fun l => toOp R (z l)) c
    (mem_wild.2 fun x o => mem_wild.1 m _ ((ofOp R).lies_iff.2 o)) (by simpa) η0
  obtain ⟨x, o, large⟩ := exists_general (ι := ι × κ) u t d mem (fun m i => toOp R (a m i.1) * p i.2) (fun m i => q i.2 * toOp R (b m i.1)) Prod.snd η0
  have : 0 ≤ Fintype.card ι * η := by positivity
  refine ⟨ofOp R (∑ k, p k * x k * q k), fun l => le_trans (by simp) (((ofOp R).rank_map _).trans_le ((comm x o l).trans (by linarith))), fun m => ?_⟩
  have k := (large m).trans_eq (congrArg (· + η) ((ofOp R).rank_map _).symm)
  have := (IsRank.add_le _ _).trans (add_le_add (IsRank.sum_le_card fun i => (IsRank.mid (ρ (a m i)) _ (ρ (b m i))).trans near) k)
  simp [-OpHom.rank_map, Fintype.sum_prod_type, mul_sub, sub_mul, mul_sum, sum_mul, mul_assoc] at this ⊢; linarith

theorem hall_quiver [Finite V] {w : V → Op N} (m : ∀ v, w v ∈ wilds ρ) {s t : J → V} {x y : J → R} (hom : ∀ j, w (t j) * ρ (y j) = ρ (x j) * w (s j))
    (pos : 0 < ε) : ∃ ψ : V → R, (∀ j, ‖ψ (t j) * y j - x j * ψ (s j)‖ ≤ ε) ∧ ∀ v, ‖w v‖ ≤ ‖ψ v‖ + ε := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, c, m⟩ := Site.exists_large (eventually_all.2 m)
  obtain ⟨U, u, o⟩ := exists_lies (x, y)
  simp only [lies_prod, lies_pi] at o
  obtain ⟨E, T, units, cT, off, l⟩ := exists_units (Option (V × Bool)) R (c.union u)
  rw [Set.disjoint_union_left] at off
  have cw (i j v) := wild_commute (m v) (l i j) off.1
  have cU {x : R} (o : Lies U x) (i j) := ((l i j).apart o off.2.symm).commute
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (Fintype.card (Option (V × Bool)))
  obtain ⟨ψ, comm, large⟩ := hall_commute (ρ := ρ) (φ := ∑ v, ρ (E (some (v, true)) (some (v, false))) * w v) (c.union cT)
    (sum_mem fun v _ => mul_mem (wild_of_lies ((l ..).mono (by simp))) (wild_mono (m v) (by simp)))
    (z := fun j => E (some (t j, true)) (some (s j, true)) * x j + E (some (t j, false)) (some (s j, false)) * y j) (fun j => by
      simp [Commute, SemiconjBy, mul_add, add_mul, mul_sum, sum_mul, mul_assoc, ← (cw _ _ _).left_comm, ← ((cU (o.1 j) _ _).map ρ).left_comm,
        ← ((cU (o.2 j) _ _).map ρ).left_comm, (units.map ρ).mul', hom])
    (fun v k => E k (some (v, true))) (fun v k => E (some (v, false)) k) η0
  refine ⟨fun v => entry E (some (v, true)) (some (v, false)) ψ, fun j => ?_, fun v => le_trans ?_ ((large v).trans (add_le_add le_rfl ?_))⟩
  · have : ‖entry E (some (t j, true)) (some (s j, false)) _‖ ≤ ε := (IsRank.sum_le_card fun _ => (IsRank.mid ..).trans (comm j)).trans small.le
    simpa [mul_add, add_mul, units.entry_mul (cU (o.1 j)), units.entry_mul (cU (o.2 j)), units.entry_mul' (cU (o.1 j)), units.entry_mul' (cU (o.2 j))] using this
  · simp [-Fintype.sum_option, mul_sum, mul_assoc, ← (cw _ _ _).eq, (units.map ρ).mul']; rw [← sum_mul, (units.map ρ).sum, one_mul]
  · exact (le_mul_of_one_le_left η0.le (mod_cast Fintype.card_pos)).trans small.le

variable (ρ) in
structure IsRetraction {I : Type} (l : Filter I) (ψ : I → Op N → R) : Prop where
  act (x) : Tendsto (ψ · (ρ x)) l (𝓝 x)
  add {v w} : v ∈ wilds ρ → w ∈ wilds ρ → Tendsto (fun i => ψ i (v + w) - (ψ i v + ψ i w)) l (𝓝 0)
  mul {w} (x y) : w ∈ wilds ρ → Tendsto (fun i => ψ i (ρ x * w * ρ y) - x * ψ i w * y) l (𝓝 0)
  large {w} : w ∈ wilds ρ → ∀ ε > 0, ∀ᶠ i in l, ‖w‖ ≤ ‖ψ i w‖ + ε

variable (ρ) in
theorem exists_retraction : ∃ (I : Type) (l : Filter I) (ψ : I → Op N → R), l.NeBot ∧ IsRetraction ρ l ψ := by
  classical
  obtain ⟨I, l, ψ, ne, hom, large⟩ : ∃ (I : Type) (l : Filter I) (ψ : Op N → I → R), l.NeBot ∧
      (∀ {v w x y}, v ∈ wilds ρ → w ∈ wilds ρ → v * ρ y = ρ x * w → Tendsto (fun i => ψ v i * y - x * ψ w i) l (𝓝 0)) ∧
        ∀ w ∈ wilds ρ, ∀ ε > 0, ∀ᶠ i in l, ‖w‖ ≤ ‖ψ w i‖ + ε := by
    have this (i : Finset (wilds ρ) × Finset R × ℕ) := hall_quiver (w := fun v : i.1 => v.1.1) (fun v => v.1.2)
      (fun j : {j : i.1 × i.1 × i.2.1 × i.2.1 // j.1.1.1 * ρ j.2.2.2.1 = ρ j.2.2.1.1 * j.2.1.1.1} => j.2) (Nat.one_div_pos_of_nat (α := ℝ) (n := i.2.2))
    choose ψ hom large using this
    have zero : Tendsto (fun i : Finset (wilds ρ) × Finset R × ℕ => 1 / (i.2.2 + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop_atTop.2 fun n => ⟨(∅, ∅, n), fun _ h => h.2.2⟩)
    refine ⟨_, atTop, fun w i => if h : ∃ m, ⟨w, m⟩ ∈ i.1 then ψ i ⟨_, h.2⟩ else 0, inferInstance, fun {v w x y} a b e => ?_, fun w m ε pos => ?_⟩
    · refine squeeze_zero_norm' ((eventually_ge_atTop ({⟨v, a⟩, ⟨w, b⟩}, {x, y}, 0)).mono fun i h => ?_) zero
      have p : (⟨v, a⟩ ∈ i.1 ∧ ⟨w, b⟩ ∈ i.1) ∧ x ∈ i.2.1 ∧ y ∈ i.2.1 := by simpa [Prod.le_def, insert_subset_iff] using h
      simpa [a, b, p] using hom i ⟨(⟨_, p.1.1⟩, ⟨_, p.1.2⟩, ⟨_, p.2.1⟩, ⟨_, p.2.2⟩), e⟩
    filter_upwards [eventually_ge_atTop ({⟨w, m⟩}, ∅, 0), zero.eventually_le_const pos] with i h k
    have p := h.1 (mem_singleton_self _)
    simpa [m, p] using (large i ⟨_, p⟩).trans (add_le_add le_rfl k)
  obtain ⟨Q, _, π, ker⟩ := exists_reduced R l
  have eq {f g} : π f = π g ↔ Tendsto (fun i => f i - g i) l (𝓝 0) := by rw [← sub_eq_zero, ← map_sub]; exact ker _
  let δ := π.comp (Pi.constRingHom I R)
  replace hom {v w} (x y) (a : v ∈ wilds ρ) (b : w ∈ wilds ρ) (e : v * ρ y = ρ x * w) : π (ψ v) * δ y = δ x * π (ψ w) :=
    (map_mul ..).symm.trans ((eq.2 (hom a b e)).trans (map_mul π (fun _ => x) _))
  have act := act_mem_wilds ρ
  have left {w} (x) (m : w ∈ wilds ρ) : π (ψ (ρ x * w)) = δ x * π (ψ w) := by simpa using hom x 1 (mul_mem (act x) m) m
  have right {w} (y) (m : w ∈ wilds ρ) : π (ψ (w * ρ y)) = π (ψ w) * δ y := by simpa [eq_comm] using hom 1 y m (mul_mem m (act y))
  have add {v w} (a : v ∈ wilds ρ) (b : w ∈ wilds ρ) : π (ψ (v + w)) = π (ψ v) + π (ψ w) := by
    obtain ⟨S, c, p, q⟩ := Site.exists_large (Eventually.and a b)
    obtain ⟨E, T, units, -, d, o⟩ := exists_units Bool R c
    have k (i) : δ (E i i) * π (ψ (v + w)) = δ (E i i) * (π (ψ v) + π (ψ w)) := by
      have m := add_mem (mul_mem a (act (E i true))) (mul_mem b (act (E i false)))
      rw [mul_add, ← hom _ (E true i) m a, ← hom _ (E false i) m b, ← hom _ (E true i + E false i) m (add_mem a b), δ.map_add, mul_add]
      all_goals simp [add_mul, mul_add, mul_assoc, (units.map ρ).mul, (wild_commute p (o _ _) d).eq, (wild_commute q (o _ _) d).eq]
    simpa only [← sum_mul, (units.map δ).sum, one_mul] using Fintype.sum_congr _ _ k
  choose t reg using fun i => OpField.regular (ψ 1 i)
  have inv : π t * π (ψ 1) = 1 ∧ π (ψ 1) * π t = 1 := by
    have k {p : I → R} (a : ∀ i, p i * p i = p i) (b : ∀ i, ‖ψ 1 i‖ ≤ ‖p i‖) : π p = 1 := (eq.2 <| Metric.tendsto_nhds.2 fun ε pos =>
      (large 1 (one_mem _) _ (half_pos pos)).mono fun i h => by
        rw [dist_zero_right, norm_sub_rev, Pi.one_apply, rank_one_sub (a i)]; linarith [b i, IsRank.one (A := Op N)]).trans π.map_one
    rw [← map_mul, ← map_mul]
    exact ⟨k (fun i => by simp only [Pi.mul_apply]; rw [mul_assoc, ← mul_assoc (ψ 1 i), reg])
      fun i => by simpa [← mul_assoc, reg] using rank_mul_le_right (ψ 1 i) (t i * ψ 1 i),
      k (by simp [← mul_assoc, reg]) fun i => by simpa [reg] using rank_mul_le_left (ψ 1 i * t i) (ψ 1 i)⟩
  have comm (x) : δ x * π t = π t * δ x := by
    linear_combination (norm := noncomm_ring) π t * hom x x (one_mem _) (one_mem _) (by simp) * π t - inv.1 * (δ x * π t) + π t * δ x * inv.2
  refine ⟨I, l, fun i w => (ψ w * t) i, ne, fun x => tendsto_sub_nhds_zero_iff.1 (eq.1 (?_ : _ = δ x)), fun {v w} a b => eq.1 (?_ : _ = π (ψ v * t + ψ w * t)),
    fun {w} x y m => eq.1 (?_ : _ = π (Pi.constRingHom I R x * (ψ w * t) * Pi.constRingHom I R y)), fun {w} m ε pos => ?_⟩
  · rw [map_mul, ← mul_one (ρ x), left x (one_mem _), mul_assoc, inv.2, mul_one]
  · simp only [map_add, map_mul, add a b, add_mul]
  · simp only [map_mul, right y (mul_mem (act x) m), left x m]; simp only [mul_assoc, comm]; rfl
  filter_upwards [large w m _ (half_pos pos), Metric.tendsto_nhds.1 (eq.1 (by simp [mul_assoc, inv] : π (ψ w) = π (ψ w * t * ψ 1))) _ (half_pos pos)] with i a b
  have := IsRank.le_add (ψ w i) ((ψ w * t) i * ψ 1 i); have := rank_mul_le_left ((ψ w * t) i) (ψ 1 i)
  rw [dist_zero_right, Pi.mul_apply] at b; linarith

omit [IsHard (lin R)] in
theorem IsRetraction.eval {I : Type} {l : Filter I} {ψ : I → Op N → R} (h : IsRetraction ρ l ψ) {φ : ι → Op N} (m : ∀ k, φ k ∈ wilds ρ) (E : Affine R ι) :
    E.eval ρ φ ∈ wilds ρ ∧ Tendsto (fun i => ψ i (E.eval ρ φ) - E.eval (.id R) fun k => ψ i (φ k)) l (𝓝 0) := by
  obtain ⟨c, s⟩ := E
  induction s with
  | nil => simpa [Affine.eval, act_mem_wilds, tendsto_sub_nhds_zero_iff] using h.act c
  | cons t s k =>
    have e {A : Type} [Ring A] (ρ : R →+* A) (φ) : Affine.eval ⟨c, t :: s⟩ ρ φ = ρ t.1 * φ t.2.1 * ρ t.2.2 + Affine.eval ⟨c, s⟩ ρ φ := add_left_comm ..
    have a := mul_mem (mul_mem (act_mem_wilds ρ t.1) (m t.2.1)) (act_mem_wilds ρ t.2.2)
    simp only [e]
    refine ⟨add_mem a k.1, ?_⟩
    convert ((h.add a k.1).add (h.mul t.1 t.2.2 (m t.2.1))).add k.2 using 2 <;> simp only [RingHom.id_apply, add_zero]; abel

theorem hall_lin {φ : ι → Op N} (m : ∀ i, φ i ∈ wilds ρ) (E : J → Affine R ι) (solves : ∀ j, (E j).eval ρ φ = 0) (P : μ → Affine R ι) (pos : 0 < ε) :
    ∃ ψ : ι → R, (∀ j, ‖(E j).eval (.id R) ψ‖ ≤ ε) ∧ ∀ k, ‖(P k).eval ρ φ‖ ≤ ‖(P k).eval (.id R) ψ‖ + ε := by
  obtain ⟨I, l, ψ, _, h⟩ := exists_retraction ρ
  refine Exists.imp' (fun i k => ψ i (φ k)) (fun _ => id) (Eventually.exists (f := l) ((eventually_all.2 fun j => ?_).and (eventually_all.2 fun k => ?_)))
  · simpa [solves] using ((h.act 0).sub (h.eval m (E j)).2).norm.eventually_le_const (u := ε) (by simpa)
  filter_upwards [h.large (h.eval m (P k)).1 _ (half_pos pos), (h.eval m (P k)).2.norm.eventually_le_const (u := ε / 2) (by simpa)] with i a b
  linarith [IsRank.le_add (ψ i ((P k).eval ρ φ)) ((P k).eval (.id R) fun k => ψ i (φ k))]

end FormsAsCovers.Hall
