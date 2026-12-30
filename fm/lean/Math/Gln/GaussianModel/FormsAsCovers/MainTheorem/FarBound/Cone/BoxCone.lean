import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.FlagUpperBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.TwistLattices

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset
open Ser (C)
open scoped ENNReal Pointwise

variable {K F G : Type} [OpField K] [OpField F] [Consts K F] {B S : Degrees K F} {A 𝔠 𝒪 : Subring F} {P : Lat B} {Γ : Grid K F} {c k T m n r M : ℕ} {u d η e : ℝ}

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] length

variable [Variable P.φ]

variable (S P n) in
abbrev coneOf := (Chain.const S n P).lat

variable (P n) in
abbrev spread (Z : Submodule P.V.R P.N) : Submodule P.V.R (Amb P.φ) := graded P.φ fun i => if i < n then Z else P.hi

variable (P) in
abbrev shift (c : ℕ) := induced P.φ (var F ^ c)

theorem spread_hi : spread P n P.hi = (coneOf S P n).hi := by simp only [spread, ite_self]; exact (Chain.const S n P).hi_eq.symm

theorem len_coneOf : (coneOf S P n).base.space.len = n * P.base.space.len := by
  rw [Pair.len_eq, Pair.len_eq]; refine (congrArg (fun Z => (length P.V Z (spread P n P.lo)).toReal) (spread_hi (S := S))).symm.trans (?_ : _ = n * (length P.V P.hi P.lo).toReal)
  rw [gauge_graded (n := n) fun i l => by simp [l.not_gt], sum_congr rfl fun i l => by rw [ite_eq_left (mem_range.1 l), ite_eq_left (mem_range.1 l)]]; simp

theorem spread_mono : Monotone (spread P n) := fun _ _ l => graded_mono fun i => by split_ifs; exacts [l, le_rfl]

theorem between_spread {Z} (z : P.Between Z) : (coneOf S P n).Between (spread P n Z) := ⟨spread_mono z.lo, (spread_mono z.hi).trans spread_hi.le, (coneOf S z.quot n).stable⟩

theorem cone_spread {Y} (y : P.Between Y) (Z x) : cone (length P.V) (induced P.φ (C x) * shift P c) (spread P n Y) (spread P n Z) ≤
    n * cone (length P.V) (P.φ x) Y Z + c * length P.V Y Z := by
  refine ((length P.V).anti_right (Y' := graded P.φ ((fun i => if i < c then ⊥ else Y.map (P.φ x)) ⊔ fun i => if i < n then Z else P.hi))
    (graded_sup.trans_le (sup_le_sup_right (graded_le.2 fun i v m => ?_) _))).trans ?_
  · split_ifs at m with l
    · simp [show v = 0 from m]
    obtain ⟨v, m, rfl⟩ := m; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
    exact ⟨into P.φ i v, into_mem (by split_ifs; exacts [m, y.hi m]), by rw [Module.End.mul_apply, var_into, C_into]⟩
  rw [gauge_graded (n := n) fun i l => Gauge.eq_zero _ (by simp [l.not_gt])]
  refine (sum_le_sum (g := fun i => cone (length P.V) (P.φ x) Y Z + if i ∈ range c then length P.V Y Z else 0) fun i l => ?_).trans ?_
  · simp only [Pi.sup_apply, mem_range.1 l, ite_true, mem_range]; split_ifs <;> simp [cone]
  rw [sum_add_distrib, sum_ite_mem]; exact add_le_add (by simp) ((sum_le_sum_of_subset inter_subset_right).trans (by simp))

theorem keeps_cone {Z} (z : (coneOf S P n).Between Z) {x} (b : x ∈ B.sec m) (s : x ∈ S.sec c) {v} (k : v ∈ Z) : induced P.φ (C x) (shift P c v) ∈ Z := by
  rw [← Module.End.mul_apply, ← map_mul]
  exact z.stable (c := m + c) ⟨c, le_add_self, x, ⟨by simpa using B.mul b (B.const c 1), s⟩, (var_comm _).pow_left c⟩ _ k

theorem nonempty_layers {D I : Set F} {Q : ℕ → Submodule P.V.R P.N} (sub : (Γ.sec (T + 1) (m + 1) : Set F) ⊆ D) (sec : ∀ x ∈ D, x ∈ S.sec c ∧ ∃ m, x ∈ B.sec m) (anti : Antitone Q)
    (q : ∀ j, P.Between (Q j)) (ends : Q 0 = P.hi ∧ Q M = P.lo) (step : ∀ j, times P.φ I (Q j) ≤ Q (j + 1)) (n0 : 0 < n) (u0 : 0 < u) (d0 : 0 ≤ d) (e0 : 0 ≤ e)
    (size : ∀ j, length P.V (Q j) (Q (j + r)) ≤ .ofReal e) (cones : ∀ x κ, Boxes.HasBoundedFibreZeros Γ (T + 1) (m + 1) x κ → ∀ j, cone (length P.V) (P.φ x) (Q j) (Q (j + r)) ≤ .ofReal (κ * u + d)) :
    Nonempty (Layers (coneOf S P n) (n * u) (n * d + c * e) D I Γ T m r M C.toRingHom) := by
  refine ⟨shift P c, fun a => ((var_comm a).pow_left c).map (induced P.φ), sub, fun Z z => ⟨fun x v k => ?_, times_le.2 ?_⟩, fun j => spread P n (Q j),
    spread_mono.comp_antitone anti, (between_spread <| q ·), ⟨(congrArg _ ends.1).trans spread_hi, congrArg (spread P n) ends.2⟩,
    fun j => times_le.2 fun x m _ mem => ?_, by positivity, by positivity, fun x κ cost j => (cone_spread (q j) (Q (j + r)) x).trans ?_⟩
  · simpa only [shift, pow_zero, map_one] using! keeps_cone z (B.const 0 x) (S.const 0 x) k
  · rintro x m _ ⟨v, k, rfl⟩; obtain ⟨s, _, b⟩ := sec x m; exact keeps_cone z b s k
  · refine (graded_le (φ := P.φ) (Z := (spread P n (Q (j + 1))).comap (induced P.φ (C x)))).2 (fun i v k => ?_) mem
    rw [Submodule.mem_comap, C_into]; refine into_mem ?_; split_ifs at k ⊢; exacts [step j (mem_times m k), (q 1).hi (step 0 (mem_times m (ends.1.ge k)))]
  have := cost.mem.2
  grw [cones x κ cost, size]; simp only [← nsmul_eq_mul, ← ENNReal.ofReal_nsmul]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; apply ENNReal.ofReal_le_ofReal; simp only [nsmul_eq_mul]; linarith

variable (S P n) in
def flat : Lat B := { coneOf S P n with
  φ := (induced P.φ).comp C.toRingHom
  keeps {c m x _} b mem := (graded_le (φ := P.φ) (X := (Chain.const S n P).rows m) (Z := .comap (induced P.φ (C x)) (graded P.φ ((Chain.const S n P).rows (m + c))))).2 (fun i v k => by
    rw [Submodule.mem_comap, C_into]; refine into_mem ?_; unfold Chain.rows at *; split_ifs at k
    exacts [by rw [ite_eq_left (by omega)]; exact P.keeps b k, by simp [show v = 0 from k]]) mem
  stable {_ x} b _ mem := (graded_le (φ := P.φ) (X := (Chain.const S n P).cut) (Z := .comap (induced P.φ (C x)) (spread P n P.lo))).2 (fun i v k => by
    rw [Submodule.mem_comap, C_into]; refine into_mem ?_; unfold Chain.cut at k; split_ifs at k ⊢; exacts [P.stable b _ k, P.between_hi.stable b _ k]) mem }

theorem exists_true {ξ : F} (ring : ∀ x, x ∈ 𝒪 ↔ ∃ m, x ∈ B.sec m) (skoda : 𝒪.toAddSubgroup ≤ .closure (Submonoid.powers ξ * (𝒪 ∩ S.sec c : Set F))) {Z : Submodule P.V.R (Amb P.φ)}
    (z : (coneOf S P n).Between Z) (keeps : Z ≤ Z.comap (induced P.φ (C ξ))) : letI Y := times ((induced P.φ).comp C.toRingHom) 𝒪 Z
    (flat S P n).Between Y ∧ (coneOf S P n).Between Y ∧ length P.V Y Z ≤ c * length P.V P.hi P.lo := by
  let φ := (induced P.φ).comp C.toRingHom; let Y := times φ 𝒪 Z
  have comm (c x v) : shift P c (φ x v) = φ x (shift P c v) := LinearMap.congr_fun (((var_comm (C x)).pow_left c).map (induced P.φ)) v
  have var {Z : Submodule P.V.R (Amb P.φ)} (z : (coneOf S P n).Between Z) (c) : Z ≤ Z.comap (shift P c) := fun v k => by simpa only [map_one] using! keeps_cone z (B.const 0 1) (S.const c 1) k
  have a : (flat S P n).Between Y := ⟨fun _ k => le_times (φ := φ) 𝒪.one_mem (z.lo k), (times_le (φ := φ) (Z' := (flat S P n).hi)).2 fun x m v k => ((ring x).1 m).elim fun _ b => (flat S P n).between_hi.stable b _ (z.hi k),
    fun b _ k => times_times (φ := φ) (fun _ p _ => 𝒪.mul_mem p) (mem_times ((ring _).2 ⟨_, b⟩) k)⟩
  have b : (coneOf S P n).Between Y := ⟨a.lo, a.hi, by
    rintro _ _ ⟨j, -, x, m, rfl⟩ v k
    rw [map_mul]; exact (times_le (Z' := Y.comap (shift P j))).2 (fun x m v k => (congrArg (· ∈ Y) (comm j x v)).mpr (mem_times m (var z j k))) (a.stable m.1 _ k)⟩
  have le : Y.map (shift P c) ≤ Z := Submodule.map_le_iff_le_comap.2 <| times_le.2 fun x m v k => by
    rw [Submodule.mem_comap, comm]; replace m := skoda m
    induction m using AddSubgroup.closure_induction with
    | mem _ m =>
      obtain ⟨_, ⟨j, rfl⟩, x, m, rfl⟩ := m; obtain ⟨_, b⟩ := (ring x).1 m.1
      rw [map_mul]; exact (subspaceStabilizer₂ φ Z).pow_mem (x := ξ) keeps j _ (keeps_cone z b m.2 k)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | neg _ _ p => rw [map_neg]; exact neg_mem p
  have self {Z : Submodule P.V.R (Amb P.φ)} (z : (coneOf S P n).Between Z) := Submodule.map_le_iff_le_comap.2 (var z c)
  have := cone_spread (n := n) (c := c) P.between_hi P.lo 1
  rw [map_one, map_one, one_mul, spread_hi (S := S), show cone _ (P.φ 1) P.hi P.lo = 0 from Gauge.eq_zero _ (by simp [Module.End.one_eq_id]), mul_zero, zero_add] at this
  exact ⟨a, b, ((length P.V).anti_right (sup_le le z.lo)).trans ((cone_mono (length P.V) (c := shift P c) (Z := Y) b.hi (self (Lat.between_hi _)) (self b) (self (Lat.between_lo _)) (pair_ne (coneOf S P n).base)).trans this)⟩

omit [Variable P.φ] in
theorem IsTightWithSymbols.abs_le {x : G → F} {w : Word G} (h : IsTightWithSymbols A P η x) (fits : w.Fits x) (adds : w.Adds A P e x) {Y Z Y' Z'} (y : P.Between Y) (z : P.Between Z) (y' : P.Between Y')
    (z' : P.Between Z') (l : Z ≤ Y ⊓ Z') (k : Y ⊔ Z' ≤ Y') (a : (length P.V).real Y' Y ≤ u) (b : (length P.V).real Z' Z ≤ u) :
    |w.piece A P x Y' Z' - w.piece A P x Y Z| ≤ e + w.cost * (u + η) := by
  rw [le_inf_iff] at l; rw [sup_le_iff] at k
  have pos (Y Z) : 0 ≤ w.piece A P x Y Z := (fits.map P.φ).mem.1
  refine _root_.abs_le.2 ⟨?_, ?_⟩ <;> linarith [adds y' y z l.1 k.1, adds y' z' z l.2 k.2, (h.sub_mem fits y' y z l.1 k.1).2, (h.sub_mem fits y' z' z l.2 k.2).2, h.piece_le fits y' y,
    h.piece_le fits z' z, pos Y' Y, pos Z' Z, mul_le_mul_of_nonneg_left a w.cost_gauge_bound_nonneg, mul_le_mul_of_nonneg_left b w.cost_gauge_bound_nonneg]

end FormsAsCovers.Summit.Far.Cone
