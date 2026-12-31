import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.Gauge
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BezoutCones

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Filter
open Boxes (HasBoundedFibreZeros)
open scoped ENNReal

variable {K F G N ι : Type} [OpField K] [OpField F] [Consts K F] {V : Values} [AddCommGroup N] {f : G → F} {p : System G}

def Solves (act : FreeRing G → N → N) (X Y : Set N) (p : System G) (v : N) : Prop :=
  ∃ x : p.ι → N, (∀ i, x i ∈ X) ∧ (∀ k, ∑ i, act (p.b k i) (x i) ∈ Y) ∧ ∑ i, act (p.a i) (x i) - v ∈ Y

variable [Module V.R N] {φ : F →+* Module.End V.R N}

theorem cls_mem_solved {P : Pair N V} (h : ∀ g, φ (f g) ∈ P.ring) {v} : P.cls v ∈ (P.ops (φ <| f ·)).solved p ↔ Solves (φ <| FreeRing.lift f ·) P.hi P.lo p v.1 := by
  have sum (a : p.ι → FreeRing G) (x : p.ι → P.hi) : ∑ i, (P.ops (φ <| f ·)).act (a i) (P.cls (x i)) =
      P.cls (∑ i, ⟨φ (FreeRing.lift f (a i)) (x i), (lift_mem (S := P.ring.comap φ) h (a i)).1 _ (x i).2⟩) :=
    (Finset.sum_congr rfl fun i _ => by rw [← clsOf_eq (x i).2, act_clsOf h _ (x i).2, ← clsOf_eq]).trans (map_sum ..).symm
  rw [Ops.mem_solved, P.cls_surjective.comp_left.exists]
  simp only [Function.comp, sum, ← sub_eq_zero (b := P.cls v), ← map_sub, Pair.cls_eq_zero, Submodule.coe_sub, Submodule.coe_sum]
  exact ⟨fun ⟨x, a, b⟩ => ⟨_, fun i => (x i).2, fun k => by simpa only [Submodule.coe_sum] using! P.cls_eq_zero.1 (a k), b⟩,
    fun ⟨x, m, a, b⟩ => ⟨fun i => ⟨x i, m i⟩, fun k => P.cls_eq_zero.2 (by simpa only [Submodule.coe_sum] using! a k), b⟩⟩

theorem Solves.length_le {X Y : Set F} {c} (s : Solves (FreeRing.lift f · * ·) X Y p c) {P : Pair N V} (h : ∀ g, φ (f g) ∈ P.ring) (le : P.lo ≤ P.hi) {Z}
    (a : times φ X Z ≤ P.hi) (b : times φ Y Z ≤ P.lo) : length V ⊤ ((P.ops (φ <| f ·)).solved p) ≤ length V P.hi (Z.map (φ c) ⊔ P.lo) := by
  refine (length_top P _).trans_le (Gauge.anti_right _ (sup_le ?_ (P.le_preimage le _)))
  rintro _ ⟨z, m, rfl⟩; obtain ⟨x, mem, zero, eq⟩ := s
  replace eq := b (mem_times eq m); simp only [map_sub, map_sum, map_mul, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply] at eq
  have hi (i) := a (mem_times (φ := φ) (mem i) m)
  exact ⟨⟨_, (P.hi.sub_mem_iff_right (sum_mem fun i _ => (lift_mem (S := P.ring.comap φ) h (p.a i)).1 _ (hi i))).1 (le eq)⟩,
    (cls_mem_solved h).2 ⟨_, hi, fun k => by simpa using b (mem_times (zero k) m), eq⟩, rfl⟩

variable [Serves K F] [Algebra ℚ F] {Γ : Grid K F} {E : Free Γ} [Algebra ℚ E.R] [RamanujanBound.BigLength E.R] (eq : length E.values = E.G) {𝓜} (h : E.HasModels 𝓜) {T n : ℕ}
  (pos : 0 < n) {P : Pair E.N E.values} {X Y : Submodule Kᵐᵒᵖ F} (keeps : ∀ g, E.φ (f g) ∈ P.ring) (row : E.row T n ≤ P.hi)
  (hi : ∀ v ∈ P.hi, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ X) (lo : ∀ v ∈ P.lo, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ Y)
include eq h pos keeps row hi lo

theorem exists_solves (p) : ∃ c, Solves (FreeRing.lift f · * ·) (X : Set F) Y p c ∧
    ∃ κ, HasBoundedFibreZeros Γ (T + 1) (n + 1) c κ ∧ κ ≤ (P.space.len - (P.ops (E.φ <| f ·)).type p) / (n * E.u) + 4 := by
  have u0 := E.pos
  let J : Submodule Kᵐᵒᵖ F := ⟨⟨⟨{c | Solves (FreeRing.lift f · * ·) (X : Set F) Y p c}, fun ⟨x, a, b, c⟩ ⟨y, d, e, g⟩ => ⟨x + y, fun i => X.add_mem (a i) (d i),
    fun k => by simpa [mul_add, Finset.sum_add_distrib] using Y.add_mem (b k) (e k), by simpa [mul_add, Finset.sum_add_distrib, sub_add_sub_comm] using Y.add_mem c g⟩⟩, 0, by simp⟩,
    fun c _ ⟨x, a, b, d⟩ => ⟨c • x, fun i => X.smul_mem c (a i), fun k => Set.mem_of_eq_of_mem ((Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm).trans (Finset.sum_mul ..).symm)
      (Y.smul_mem c (b k)), Set.mem_of_eq_of_mem (by rw [smul_sub, Finset.smul_sum]; exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm)) (Y.smul_mem c d)⟩⟩
  have sum (a : p.ι → F) (x : p.ι → E.N) (s : Finset _) : ∀ᶠ σ : E.N → F in 𝓜, σ (∑ i ∈ s, E.φ (a i) (x i)) = ∑ i ∈ s, a i * σ (x i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using h.add 0 0
    | cons i s _ k => filter_upwards [k, h.smul (a i) (x i), h.add (E.φ (a i) (x i)) (∑ i ∈ s, E.φ (a i) (x i))] with σ a b c; simp [a, b, c]
  obtain ⟨c, mem, cost⟩ := Boxes.exists_hasBoundedFibreZeros E (T := T) (J := J) (V := P.preimage ((P.ops (E.φ <| f ·)).solved p)) pos fun t τ z => by
    rw [← Submodule.span_eq (_ ⊓ E.row t n), E.G.span_eq_zero]
    rintro _ ⟨⟨v, k, rfl⟩, r⟩
    rw [← E.G.map_bot, Submodule.map_span, Set.image_singleton]; refine h.null r ?_
    obtain ⟨x, a, b, c⟩ := (cls_mem_solved (V := E.values) keeps).1 k
    filter_upwards [h.mem r, eventually_all.2 fun i => hi _ (a i), eventually_all.2 fun k => (lo _ (b k)).and (sum (FreeRing.lift f <| p.b k ·) x .univ), lo _ c,
      sum (FreeRing.lift f <| p.a ·) x .univ, h.add (∑ i, E.φ (FreeRing.lift f (p.a i)) (x i) - v) v] with σ r a b c d e
    exact z _ ⟨⟨_, a, fun k => (b k).2 ▸ (b k).1, by rw [sub_add_cancel] at e; simpa [← d, e] using c⟩, r⟩
  refine ⟨c, mem, _, cost, ?_⟩
  gcongr; rw [← eq]
  exact (ENNReal.toReal_mono (length_ne (V := E.values) _ _) (((length E.values).mono_left row).trans (length_top P _).ge)).trans (codim_eq' _).le

theorem sum_le_tile (w : Word G) (fits : w.Fits f) [Fintype ι] {Q : ι → Pair N V} {Z : ι → Submodule V.R N} {u d : ℝ} (u0 : 0 < u) (d0 : 0 ≤ d)
    (cell : ∀ i, (∀ g, φ (f g) ∈ (Q i).ring) ∧ (Q i).lo ≤ (Q i).hi ∧ times φ X (Z i) ≤ (Q i).hi ∧ times φ Y (Z i) ≤ (Q i).lo)
    (cones : ∀ c κ, HasBoundedFibreZeros Γ (T + 1) (n + 1) c κ → ∑ i, length V (Q i).hi ((Z i).map (φ c) ⊔ (Q i).lo) ≤ .ofReal (κ * u + d)) :
    ∑ i, w.on ((Q i).ops (φ <| f ·)) ≤ (w.on (P.ops (E.φ <| f ·)) / (n * E.u) + 4 * w.cost) * u + w.cost * d := by
  have e0 := E.pos
  have v (i) : w.L.Valid ((Q i).ops (φ <| f ·)) := Pair.valid _ fun m g n a => (fits m g n a).map _
  have one {V} (X : Ops G V) : X.type (.image 1) = X.space.len := by simp
  have := (w.R.onto (S := .univ) (l := w.l) (r := u / (n * E.u)) (η := 4 * u + d) (P.valid (ω := (E.φ <| f ·)) fun m g n a => (fits m g n a).map _) (w.valid_pi v) (by simp)
    (by positivity) fun p => by
      generalize p.subst _ = p
      obtain ⟨c, s, κ, cost, le⟩ := exists_solves eq h pos keeps row hi lo p; have κ0 := cost.mem.2
      have := ENNReal.toReal_le_of_le_ofReal (by positivity) ((Finset.sum_le_sum fun i _ => s.length_le (cell i).1 (cell i).2.1 (cell i).2.2.1 (cell i).2.2.2).trans (cones c κ cost))
      rw [ENNReal.toReal_sum fun _ _ => length_ne _ _] at this
      simp only [← Gauge.real.eq_1, codim_eq', Finset.sum_sub_distrib] at this
      simp only [Ops.type_pi, Finset.sum_apply, Pi.smul_apply, one, smul_eq_mul]
      refine le_trans (b := κ * u + d) (le_of_eq_of_le ?_ this) (by linear_combination u * le)
      first | rfl | (rw [Ops.len_pi]; rfl)).corank_le (Orders.mem_polys w.y)
  refine (w.sum_le v).trans (this.trans_eq ?_)
  simp only [Word.on, Rule.gauge, Word.cost, Pi.smul_apply, smul_eq_mul]; ring

end FormsAsCovers.Summit.Far.Cone
