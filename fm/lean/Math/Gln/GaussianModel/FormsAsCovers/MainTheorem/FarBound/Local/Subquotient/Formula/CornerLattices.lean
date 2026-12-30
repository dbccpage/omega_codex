import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.LatticeCorners
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.WideSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.GrowingFamily
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Pencils

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Boxes (Faithful isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr Room BoxBlockData Design)
open Words (Lat length)

variable {P P₀ I J α K Ψ : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} (B : Diagonal.Base X) (H : P → ℝ) (l : Filter I) {A : I → Native X} (L : ∀ i, (A i).Limit)
  (W : Bool → ∀ i, (P → ℝ) → (L i).host.Sub) (F : I → P → ℝ)
local notation "𝔤" => ParametrisedFamilies.gauge _

theorem gauge_meet {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (U Y : Submodule R N) : G U (Y ⊓ U) ≤ G U Y := by
  have eq (Z : Submodule R N) := U.map_subtype_top ▸ G.map_left U.subtype ⊤ Z
  rw [eq, eq]; exact G.anti_right fun x m => ⟨m, x.2⟩

variable (J) in
structure Stage where
  Γ (i : I) : (P → ℝ) → (A i).Sub
  Z (i : I) : (A i).Sub
  ρ : I → ℝ
  (top O : I → P → ℝ)
  z : I → J → P → ℝ
  N : I → ℕ
  (b u β κ : P → ℝ)
  free (i : I) : Boxes.IsFree (A i) (Γ i) (ρ i)
  eq (j : Bool) (i : I) : W j i = (L i).lattice (z i) (O i) (Γ i (top i)) (cond j (Γ i (top i)) (Z i))
  le (i : I) : Z i ≤ Γ i (top i)
  kills (i : I) (j : J) : (IsConvex (top i - z i j) ∧ IsLarge (top i - z i j)) ∧ Γ i (top i - z i j) ≤ Z i ∧ IsConvex (F i - z i j + O i)
  nonneg : 0 ≤ z
  room (i : I) : IsConvex (F i + O i)
  mem (i : I) : ∃ j, z i j = N i • κ
  one (i : I) : 1 ≤ N i
  deep : Tendsto N l atTop
  first : IsConvex b ∧ IsLarge b
  slow : IsConvex u ∧ 0 ≤ u
  above (i : I) : IsConvex (top i - b) ∧ IsLarge (top i)
  degree (i : I) : top i + (F i + O i) = b + u + N i • β
  size : ∀ x ≥ (0 : ℝ), ∃ M, ∀ᶠ i in l, ρ i * X.vol (b + (u + x • H + N i • β)) ≤ M
  axial : (∃ e a, IsAxial e X (β - κ) a) ∧ ∀ E : B.cone, ∃ k : ℕ, E.1 ≤ k • (β - κ)
  killer : 0 ≤ κ ∧ IsConvex (β + κ) ∧ ∃ k : ℕ, κ ≤ k • (β - κ)

namespace Stage
variable {B H l L W F} (s : Stage J B H l L W F) [∀ i, Faithful (L i)] [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype α] [DecidableEq α] {V : Boxes.Surface K Ψ P₀}
  {D₀ : V.Offset} {y : P₀ → ℝ} {C : Boxes.Cross V y} {π : Boxes.Link V X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F}
  {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} (f : ScaledKernel κ t) (a : ℝ) {D E : P → ℝ}

theorem high (i) : IsConvex (s.top i) ∧ IsLarge (s.top i) := (s.above i).imp_left fun c => isConvex_congr (isConvex_add₂ c s.first.1)

theorem convex (i) (cv : IsConvex D) : IsConvex (F i + D + s.O i) := isConvex_congr (isConvex_add₂ (s.room i) cv)

theorem le_hull (j i D) : W j i D ≤ (L i).hull (s.Γ i (s.top i)) (D + s.O i) := by
  rw [s.eq]; refine iSup_le ?_; rintro (_ | k)
  · rw [Option.elim_none, Option.elim_none, sub_zero]; exact iSup₂_mono fun _ _ => Submodule.map_mono ((L i).mono (by cases j; exacts [s.le i, le_rfl]))
  exact biSup_mono fun _ m => by simpa [add_right_comm _ (s.O i)] using X.self.wide.mul m (X.self.wide.one (s.nonneg i k))

include s in
theorem le_true (j) : W j ≤ W true := fun i D => (s.le_hull j i D).trans (by rw [s.eq]; exact le_iSup_of_le .none (by simp))

theorem word_top {i} (φ : Ψ →+* Module.End (L i).R (L i).N) (R) (cv : IsConvex D) (e : s.top i + D - s.b = E) :
    word 𝔤 φ R ((L i).hull (s.Γ i (s.top i)) D) = word 𝔤 φ R ((L i).hull (s.Γ i s.b) E) :=
  e ▸ word_hull (s.free i) (L i) φ R (s.high i) s.first cv (isConvex_congr (isConvex_add₂ (s.above i).1 cv))

theorem word_bot {i} (φ : Ψ →+* Module.End (L i).R (L i).N) (R) (cv : IsConvex D) (e : s.u + s.N i • s.β - s.N i • s.κ + D = E) :
    word 𝔤 φ R ((L i).hull (s.Γ i s.b) E) ≤ word 𝔤 φ R (W false i (F i + D)) := by
  obtain ⟨j, eq⟩ := s.mem i
  rw [← s.word_top φ R (D := F i + D - s.z i j + s.O i) (isConvex_congr (isConvex_add₂ (s.kills i j).2.2 cv)) (by linear_combination (norm := module) s.degree i + e - eq), s.eq]
  exact word_mono le_rfl (le_iSup_of_le (some j) le_rfl)

variable (t) in
structure Suits (c area : ℝ) (D : Design (Block α) D₀ π C) : Prop where
  eq : s.b = D.b ∧ D.β = s.β ∧ D.κ = s.κ ∧ D.c = c
  rows (k : Block α) : D.a k = s.u + (k.level * a / t) • H
  gap : ∀ k ≠ .top, D.g k + (a / t) • H ≤ D.g .top
  room (i : I) : Room (F i + s.O i) (s.N i • s.κ) (π.pull C.A)
  small : ∀ᶠ i in l, s.N i ^ 2 * (s.ρ i * ∑ k, D.u (s.N i) k) ≤ area

abbrev total (i) := f.total (L i) (s.free i) s.first.1 s.first.2

structure AreLatticeWordData (M area ε : ℝ) (p : ∀ i, BoxBlockData (Block α) D₀ (s.total f i) π C) : Prop where
  rows (i : I) (k : Block α) : (p i).a k = s.u + (k.level * a / t) • H + s.N i • s.β
  killer (i : I) : (p i).κ = s.N i • s.κ
  whole (i : I) : ∀ k ≠ .sub, (p i).Z k = (L i).lim (s.Γ i s.b) ∧ (p i).b k = 0
  gap (i : I) : ∀ k ≠ .top, (p i).g k + (a / t) • H ≤ (p i).g .top
  words (i : I) (φ : Ψ →+* Module.End (L i).R (L i).N) (R) (k : Block α) : word 𝔤 φ R ((p i).top k) = word 𝔤 φ R (W k.isTop i (F i + (k.level * a / t) • H))
  deep : Lat.IsDeep l (p · |>.blocks.lat) {A | C.degrees.IsTame A}
  boxed : Tendsto (p · |>.blocks.lat) l (C.boxed d D₀ area)
  narrow (k : Block α) : ∀ θ > (0 : ℝ), ∀ᶠ i in l, π.pull C.A ≤ θ • ((p i).a k - (p i).κ)
  bounded : ∀ᶠ i in l, (p i).Bounded M
  kernel : ∀ᶠ i in l, length _ (.pi .univ (p i).top ⊓ (p i).blocks.lat.lo) (.pi .univ (p i).bot) ≤ .ofReal ε

theorem top_eq {N T : Type} {𝒱} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {Γ : Boxes.Total N X 𝒱} (p : BoxBlockData T D₀ Γ π C) {k} (h : p.Z k = Γ.Z ∧ p.b k = 0) :
    p.top k = Γ.row (p.a k) := (p.top_le k).antisymm (by rw [BoxBlockData.top, h.1, h.2, sub_zero]; exact le_sup_left)

variable (α D₀ π) in
set_option maxHeartbeats 1600000 in
theorem exists_areLatticeWordData (t0 : 0 < t) (a0 : 0 ≤ a) (cv : IsConvex H) (c area : ℝ) : ∃ M, ∀ ε > 0, ∃ x, ∀ ⦃C : Boxes.Cross V y⦄ ⦃D : Design (Block α) D₀ π C⦄, s.Suits t a c area D →
    ∃ p : ∀ i, BoxBlockData (Block α) D₀ (s.total f i) π C, s.AreLatticeWordData f a M x ε p := by
  obtain ⟨M, size⟩ := (eventually_all.2 fun k : Block α => (s.size (k.level * a / t) (by positivity)).elim fun M h =>
    (eventually_ge_atTop M).mono fun _ le => h.mono fun _ h => h.trans le).exists
  refine ⟨M, fun ε pos => ?_⟩
  obtain ⟨m, one, kernel⟩ := ((eventually_ge_atTop 1).and (Design.eventually_kernel (D₀ := D₀) (π := π) (Block α) c M pos)).exists
  refine ⟨m ^ 2 * area, fun C D h => ?_⟩
  obtain ⟨eb, eβ, eκ, ec⟩ := h.eq
  have deg i : D.a .sub + s.N i • D.β - (s.top i - s.b) = F i + s.O i := by
    rw [h.rows, eβ, show (Block.sub : Block α).level = 0 from rfl]; linear_combination (norm := module) -s.degree i
  let p i : BoxBlockData (Block α) D₀ (s.total f i) π C := D.plan eb (Z := fun k => cond k.isTop (s.total f i).Z ((s.total f i).row (s.top i - s.b) ⊓ (L i).lim (s.Z i)))
    (b := fun k => cond k.isTop 0 (s.top i - s.b)) (fun k => by
      have : (s.total f i).Z ≤ (s.total f i).row 0 ∧ Room (D.a k + s.N i • D.β - 0) (s.N i • D.κ) (π.pull C.A) :=
        ⟨le_iSup₂_of_le 1 (X.self.wide.one le_rfl) (by rw [map_one]; exact (Submodule.map_id _).ge), by rw [sub_zero]; exact D.room.scale (D.rows k).1 (s.one i)⟩
      cases k; exacts [this, ⟨inf_le_left, by rw [eκ]; exact deg i ▸ h.room i⟩, this, this]) m (s.one i)
  have whole i k (ne : k ≠ .sub) : (p i).Z k = (s.total f i).Z ∧ (p i).b k = 0 := by cases k <;> first | exact ⟨rfl, rfl⟩ | exact (ne rfl).elim
  have far : Tendsto (p · |>.blocks.m) l atTop := tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ one) s.deep
  have small : ∀ᶠ i in l, (p i).blocks.m * ((p i).blocks.m * ∑ k, ((p i).blocks.rows k).u) ≤ m ^ 2 * area := h.small.mono fun i le => by
    change ((m * s.N i : ℕ) * ((m * s.N i : ℕ) * ∑ k, s.ρ i * D.u (s.N i) k) : ℝ) ≤ _
    grw [← le, ← Finset.mul_sum]; exact le_of_eq (by push_cast; ring)
  have bounded : ∀ᶠ i in l, (p i).Bounded M := (eventually_all.2 size).mono fun i le => D.bounded fun k => by rw [h.rows, eβ]; exact le k
  refine ⟨p, fun i k => by rw [← h.rows, ← eβ], fun i => by rw [← eκ], whole, fun i k ne => (add_right_comm ..).trans_le (add_le_add (h.gap k ne) le_rfl), fun i φ R k => ?_,
    Boxes.Blocks.isDeep _ far small, Boxes.Blocks.tendsto_boxed _ far small, fun k _ p => s.deep.eventually (D.eventually_narrow k p), bounded, bounded.mono fun _ h => kernel D ec h⟩
  have room := isConvex_congr (V := F i + (k.level * a / t) • H + s.O i) (isConvex_add₂ (h.room i).1.1 (isConvex_smul cv (k.level * a / t)))
  have lattice := word_lattice (s.free i) (L i) φ R (Z := cond k.isTop (s.Γ i (s.top i)) (s.Z i)) (z := s.z i) (s.high i) room fun j => ⟨(s.kills i j).1,
    (s.kills i j).2.1.trans (by cases k.isTop; exacts [le_rfl, s.le i]), isConvex_congr (isConvex_add₂ (s.kills i j).2.2 (isConvex_smul cv (k.level * a / t)))⟩
  rw [← s.eq] at lattice
  obtain ne | rfl := ne_or_eq k .sub
  · rw [lattice, top_eq _ (whole i k ne), show k.isTop = true by cases k <;> trivial]
    exact (s.word_top φ R room (E := D.a k + s.N i • D.β) (by rw [h.rows, eβ]; linear_combination (norm := module) s.degree i)).symm
  have zero : ((Block.sub : Block α).level * a / t) • H = 0 := by simp [Block.level]
  have null : (L i).lim (s.Z i) ≤ (𝔤).closure ((L i).hull (s.Γ i s.b) (s.top i - s.b) ⊓ (L i).lim (s.Z i)) := by
    have le := (s.free i).hull_le (L i) s.first.1 (s.above i).1; have same := (s.free i).size_hull (L i) s.first.1 s.first.2 (s.above i).1
    have fin := (s.free i).size_lim (L i) (s.high i).1
    rw [add_sub_cancel] at le same
    exact le_iSup₂_of_le _ (bot_unique ((gauge_meet ..).trans (((𝔤).mono_left ((L i).mono (s.le i))).trans
      ((gauge_swap (y := 0) (z := 0) le.le (fin.trans_ne (by simp)) (le_add_right (fin.trans same.symm).le)).trans (by simp))))) le_rfl
  have span : (p i).top .sub = (s.total f i).span ((p i).Z .sub) (F i + s.O i) ⊔ (p i).bot .sub := deg i ▸ rfl
  have low := s.word_bot φ R convex_zero (E := D.a .sub + s.N i • D.β - s.N i • D.κ) (by rw [h.rows, eβ, eκ, zero]; module)
  rw [zero] at lattice ⊢; rw [lattice]; replace low := low.trans_eq lattice; rw [add_zero] at low ⊢; rw [span]
  refine le_antisymm (word_le (Gauge.closed_closure ..) (sup_le (le_trans (iSup₂_mono fun _ _ => Submodule.map_mono inf_le_right) le_word) (le_word.trans low)) fun _ m _ => mem_word m)
    (word_le (Gauge.closed_closure ..) (iSup₂_le fun x m => Submodule.map_le_iff_le_comap.2 (null.trans (closure_keeps _ fun v j => ?_))) fun _ m _ => mem_word m)
  exact le_times R.one_mem (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem m ⟨v, j, rfl⟩)))

end Stage
end FormsAsCovers.Summit.Far.Subquotient₃
