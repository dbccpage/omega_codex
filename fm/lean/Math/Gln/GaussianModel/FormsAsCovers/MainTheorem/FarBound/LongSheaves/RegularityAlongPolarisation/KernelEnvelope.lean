import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.CornerEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.TwistCorners

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding Native Subquotient₃ LatticeTranslates
open Wide (via via_sup via_inf via_le worse envelope)
open scoped ENNReal NNReal

theorem envelope_gauge {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {G : Gauge R} {e y : ℝ≥0} {Γ Γ' W W' : Submodule R M} (a : G Γ Γ' ≤ e) (b : G W W' ≤ y) (K c) :
    G (envelope Γ K W c) (envelope Γ' K W' c) ≤ ↑(3 * e + y) :=
  have k := via_inf a (via_le (le_refl K)); worse (via_inf a (via_sup ((G.map_le c ..).trans k) (via_sup k b)))

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {c : Numbers P} {L : A.Limit} {dom : H.1 ∈ Deg h} {y z : ℝ≥0}
  {Γ Z N : Deg h → A.Sub} {U V : L.host.Sub}

theorem envelope_lattice (top : A.Lattice Γ) (bot : A.Lattice N) {K : A.Sub} (keeps : ∀ (D : Deg h), ∀ s ∈ X.self.all.sec D, K ≤ K.comap (Wide.acting A s)) {x}
    (central : x ∈ Subring.center X.self.Ring) : A.Lattice fun a => envelope (Γ a) K (N a) (Wide.acting A x) :=
  ⟨fun _ _ s m => Wide.envelope_keeps (LinearMap.ext (Wide.acting_comm central _)) (top.maps s m) (keeps _ s m) (bot.maps s m),
    fun a => ne_top_of_le_ne_top (top.finite a) (Gauge.mono_left _ inf_le_left)⟩

variable (d) in
theorem eventually_saturated : ∀ᶠ k : ℕ in atTop, ∀ K : ℕ, ∃ C : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {h : (convex P).Convex} {A : Native X} {T J δ m η Z x M} {c : Deg h},
    A.Tame T J δ m η Z x → C ≤ J → A.Lattice M → Ahead (X.self.all.rich h) K c → letI gap (c) := 𝔤 (M c) (Z (k • 𝐩 h + c + (3 * d : ℝ) • 𝐩 h))
      gap c ≤ (d + 1) * gap ((K + 1) • 𝐩 h) + ↑(C * η) := (eventually_inner d).mono fun k inner K => (inner K).imp fun C inner P _ X h A T J δ m η Z x M c tame far lattice ahead => by
  obtain ⟨_, _, rounds, -⟩ := tame.has
  have := (inner.2 ⟨X.self.all.rich h, ⟨A.R⟩⟩ (c := c) (rounds.mono far le_rfl) (tame.twist _).keeps ahead).le (lattice.twist (-(k • 𝐩 h))).keeps
  rwa [show (X.self.all.axes h).h = 𝐩 h from rfl, add_assoc k, add_nsmul _ k, add_neg_cancel_comm, add_neg_cancel_comm] at this

namespace Numbers

theorem under_hull (lattice : A.Lattice Z) (big : X.IsBig h) (pos : 0 < c.δ) {V a} {b g : Deg h} (le : V ≤ Z a) (room : a.1 + b.1 + (c.δ / 4) • h.1 ≤ (3 * d : ℝ) • H.1 + g.1) :
    c.Under L dom 0 (Z <| · + g) (L.hull V b) := under_of_wide (W := L.hull V) (fun _ _ _ => spanned_keeps (F := X.self.wide)) fun n _ =>
  ((Gauge.le_closure_iff _).1 ((L.hull_mono le).trans ((L.hull_le big lattice a (b + (lift dom ((n : ℝ) • 𝐩 H) + (c.δ / 8) • 𝐩 h)) (div_pos pos (by simp : (0 : ℝ) < 8))).trans
    (Gauge.closure_mono _ (L.mono (lattice.mono (c := lift dom ((n + 3 * d : ℝ) • 𝐩 H) + g) (by
      change b.1 + ((n : ℝ) • H.1 + (c.δ / 8) • h.1) + a.1 + (c.δ / 8) • h.1 ≤ (n + 3 * d : ℝ) • H.1 + g.1
      exact le_of_eq_of_le (by module) ((add_le_add room (le_refl ((n : ℝ) • H.1))).trans_eq (by module))))))))).le

theorem Under.trans (u : c.Under L dom y Z U) (k : ∀ n ≤ c.b + 3, letI a := lift dom ((n + 3 * d : ℝ) • 𝐩 H); 𝔤 (Z a) (Γ a) ≤ z) : c.Under L dom (y + z) Γ U :=
  fun n l => via (u n l) ((L.gauge ..).trans (k n l))

theorem Under.inf (u : c.Under L dom y Γ U) (v : c.Under L dom z Z V) (faithful : ∀ ⦃Z⦄, A.Full Z → 𝔤 Z ⊥ ≠ ∞ → 𝔤 Z ⊥ ≤ 𝔤 (L.lim Z) ⊥) (top : A.Lattice Γ) (bot : A.Lattice Z) :
    c.Under L dom (y + z) (Γ ⊓ Z) (U ⊓ V) := fun n l => worse (via (via_both (u.mono inf_le_left n l) (v.mono inf_le_right n l)) (lim_inf faithful top bot _ _))

theorem under_kernel {E : Deg h → A.Sub} (faithful : ∀ ⦃Z⦄, A.Full Z → 𝔤 Z ⊥ ≠ ∞ → 𝔤 Z ⊥ ≤ 𝔤 (L.lim Z) ⊥) (top : A.Lattice Γ) (bot : A.Lattice N) (lattice : A.Lattice E) (le : Γ ⊓ N ≤ E)
    (big : X.IsBig h) (pos : 0 < c.δ) {V F a} {b g : Deg h} (last : V ≤ E a) (first : F ≤ Γ a) (room : a.1 + b.1 + (c.δ / 4) • h.1 ≤ (3 * d : ℝ) • H.1 + g.1)
    (near : ∀ n ≤ c.b + 3, letI a := lift dom ((n + 3 * d : ℝ) • 𝐩 H); 𝔤 (E (a + g)) (Z a) ≤ y) : c.Under L dom y Z (L.hull V b ⊔ L.hull F b ⊓ L.hull (N a) b) :=
  (((under_hull lattice big pos last room).sup (((under_hull top big pos first room).inf (under_hull bot big pos le_rfl room) faithful (top.twist g) (bot.twist g)).le
    (Γ := (E <| · + g)) (fun _ => le _) le_rfl)).trans near).le le_rfl (by simp)

end Numbers

end FormsAsCovers.Summit.Far.Slow
