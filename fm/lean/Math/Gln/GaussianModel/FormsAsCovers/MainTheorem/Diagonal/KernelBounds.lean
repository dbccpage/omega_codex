import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.KernelUpperBound

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Pairing

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal

variable {P : Type} {α : Type*} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {c : (P → ℝ) → ℝ → B.cone} {S : Pairing X} {D H w : P → ℝ} {t₀ κ : ℝ}

namespace Contacts
variable {C : S.Contacts} {s : C.State}

variable (s) in
def State.Forces (Q : Submodule S.Φᵐᵒᵖ S.U → Prop) : Prop := ∀ ⦃t⦄, s ≤ t → ∃ r ≥ t, ∀ W ≥ r.p.ker, Q W

theorem forces_all {A : Finset α} {Q : α → Submodule S.Φᵐᵒᵖ S.U → Prop} (h : ∀ a ∈ A, s.Forces (Q a)) : s.Forces (∀ a ∈ A, Q a ·) := by
  classical
  induction A using Finset.induction with
  | empty => exact fun t _ => ⟨t, le_rfl, by simp⟩
  | insert a s _ i =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact fun t l => let ⟨_, k, x⟩ := h.1 l; let ⟨r, m, y⟩ := i h.2 (l.trans k); ⟨r, k.le.trans m, fun W l => ⟨x W (m.2.1.trans l), y W l⟩⟩

theorem forces (free : S.IsFree) {Q : Submodule S.Φᵐᵒᵖ S.U → Prop}
    (h : ∀ t ≥ s, ∀ ε > 0, ∃ q : S.Rule, q.RuleLiesOnSites (.range odd \ t.T) ∧ C.Slight ε q.B ∧ ∀ W ≥ (q * t.p).ker, Q W) : s.Forces Q := fun t l =>
  let ⟨_, o, h, k⟩ := h t l _ (half_pos t.pos); (t.exists_mul free o h (half_pos t.pos) (add_halves _).le).elim fun r e => ⟨r, e.1, e.2.1 ▸ k⟩

variable {I : Type*} {l : Filter I} {𝓢 : I → S.Scene c} {Z Z' : ∀ i, Submodule (𝓢 i).R (𝓢 i).N} {r : I → ℝ≥0∞}

variable (s l D Z r) in
def State.Reaches : Prop := ∀ ε > 0, s.Forces fun W => ∀ᶠ i in l, (𝓢 i).G ((𝓢 i).row D (Z i)) ((𝓢 i).T.whole W) ≤ r i + ε

theorem State.Reaches.mono (h : s.Reaches w l Z r) (k : D ≤ w) : s.Reaches D l Z r := fun ε p _ a => (h ε p a).imp fun _ h =>
  ⟨h.1, fun W b => (h.2 W b).mono fun i => (Gauge.mono_left _ ((𝓢 i).T.prod_mono (lat_mono k) le_rfl)).trans⟩

theorem State.Reaches.step (h : s.Reaches (w + w) l Z' r) (free : S.IsFree) (t : C.TransfersDegree D w) (cv : IsConvex w) (a : IsDeep l Z) (b : IsDeep l Z')
    (takes : Takes l (D + w) Z Z') : s.Reaches D l Z r := fun ε pos _ le => by
  have half := ENNReal.half_pos pos.ne'
  obtain ⟨u, le, h⟩ := h _ half le
  obtain ⟨k, t⟩ := t.exists_odd (half_pos u.pos)
  obtain ⟨η, near, z⟩ := ((takes.terms free a b cv k w (ε := ε / 2 / k) (by simpa using pos.ne')).and eventually_mem_nhdsWithin).exists
  obtain ⟨q, ⟨o, y, f, lies, m, t⟩, slight⟩ := t η z u.countable
  obtain ⟨v, next, e, -⟩ := u.exists_mul free o slight (half_pos u.pos) (add_halves _).le
  refine ⟨v, le.le.trans next, fun W sub => ?_⟩
  have on : u.p.RuleLiesOnSites (.range odd \ u.T)ᶜ := u.on.mono (by grind)
  filter_upwards [h _ le_rfl, eventually_all.2 fun j => near _ (m j)] with i h near
  refine (Gauge.anti_right _ ((𝓢 i).T.prod_mono (SetLike.coe_mono (e ▸ sub)) le_rfl)).trans ((t.length_le free o on cv _ (Set.forall_mem_range.2 fun j => ?_)).trans
    ((Gauge.anti_right _ ?_).trans ((Gauge.map_le _ ((𝓢 i).T.act (S.y y)) ..).trans ((Gauge.triangle ..).trans ((add_le_add (iSup_le_of_div near) h).trans ?_)))))
  · rintro _ ⟨v, x, rfl⟩; exact ⟨_, Submodule.mem_iSup_of_mem j ⟨v, x, rfl⟩, (mul_smul ..).symm⟩
  · exact ((𝓢 i).T.map_whole ..).trans_le ((𝓢 i).T.prod_mono (map_ideal (free.y_ring y) fun f m => commute_of_lies (S.y.lies_iff.2 lies) (on.rel f m)) le_rfl)
  · rw [add_left_comm, ENNReal.add_halves]

theorem Halves.reaches (h : C.Halves t₀) (free : S.IsFree) {Z : ℝ → ∀ i, Submodule (𝓢 i).R (𝓢 i).N} {b} (k : 0 ≤ κ) (big : X.first ≤ κ • H)
    (deep : ∀ a ≥ 0, a ≤ b → IsDeep l (Z a)) (takes : ∀ ⦃a e D⦄, 0 ≤ a → a ≤ e → e ≤ b → D ≤ (e - a) • H → Takes l D (Z a) (Z e))
    (base : s.Reaches (t₀ • X.first) l (Z b) r) {t} (z : 0 ≤ t) : ∃ e ≤ b, b - 3 * κ * t ≤ e ∧ (0 ≤ e → s.Reaches (t • X.first) l (Z e) r) := by
  refine h.induction (Q := fun t => ∃ e ≤ b, b - 3 * κ * t ≤ e ∧ (0 ≤ e → s.Reaches (t • X.first) l (Z e) r))
    (fun t _ l => ⟨b, le_rfl, sub_le_self _ (by positivity), fun _ => base.mono (first_mono X l)⟩) (fun t z trades ⟨e, x, y, i⟩ => ?_) z
  have := mul_nonneg k z
  refine ⟨e - (t + 4⁻¹ * t) * κ, by linarith, by linarith, fun p => .step (add_smul (4⁻¹ * t) _ X.first ▸ i (by linarith)) free trades (convex_first X (by positivity))
    (deep _ p (by linarith)) (deep e (by linarith) x) (takes p (by linarith) x ?_)⟩
  rw [sub_sub_cancel, ← add_smul, mul_smul]; gcongr

theorem _root_.FormsAsCovers.Summit.Diagonal.Pairing.Scene.base_le (𝓢 : S.Scene c) {a b A Z Z'} (x : a ∈ secs X w) (y : b ∈ A) (f : S.IsFull Z) (f' : S.IsFull Z') (l : S.times A Z ≤ Z')
    (fin : 𝓢.G (𝓢.row D Z) ⊥ ≠ ∞) : (𝓢.row D Z).map (𝓢.T.act (S.x a * S.y b)) ≤ 𝓢.G.closure (𝓢.row (D + w) Z') := by
  have k := (𝓢.G.map_le (𝓢.T.act (S.x a)) ..).trans (𝓢.flat.y_le D f f' (le_trans (biSup_mono (Set.singleton_subset_iff.2 y)) l) fin).le
  grw [𝓢.T.map_lat x, add_comm] at k
  exact fun _ ⟨v, m, e⟩ => 𝓢.G.le_closure_iff.2 (nonpos_iff_eq_zero.1 k) ⟨_, ⟨v, m, rfl⟩, (mul_smul ..).symm.trans e⟩

theorem ExchangesWithinBase.forces_each.{u} (h : C.ExchangesWithinBase B) (free : S.IsFree) : ∃ E₀ : B.cone, ∀ ⦃s : C.State⦄ ⦃α : Type u⦄ (A : Finset α) (E : α → B.cone) ⦃D : α → _⦄,
    (∀ a, IsConvex (D a)) → ∀ w > (0 : ℝ), s.Forces fun W => ∀ (𝓢 : S.Scene c) ⦃Z Z' : α → _⦄,
      (∀ a ∈ A, S.IsFull (Z' a) ∧ S.IsFull (Z a) ∧ S.times (B.secs (E a + E₀)) (Z a) ≤ Z' a ∧ 𝓢.G (𝓢.row (D a + w • X.first) (Z a)) ⊥ ≠ ∞) →
        𝓢.G ((⨆ a, 𝓢.row (D a) (Z' a)) ⊔ ⨆ a ∈ A, 𝓢.row (D a + E a) (Z a)) (𝓢.T.whole W) ≤ 𝓢.G (⨆ a, 𝓢.row (D a + w • X.first) (Z' a)) (𝓢.T.whole s.p.ker) := by
  classical
  refine h.imp fun E₀ h s α A E => ?_
  have more {D} {w : ℝ} (z : 0 < w) : D ≤ D + w • X.first := le_add_of_nonneg_right (smul_nonneg z.le X.isBig_first.nonneg)
  induction A using Finset.induction with
  | empty => exact fun D _ w z t later => ⟨t, le_rfl, fun W le 𝓢 _ _ _ => 𝓢.G.mono (sup_le (iSup_mono fun _ => 𝓢.T.prod_mono (lat_mono (more z)) le_rfl) (by simp))
      (𝓢.T.prod_mono (SetLike.coe_mono (later.2.1.trans le)) le_rfl)⟩
  | insert n A _ rest => ?_
  intro D cv w pos _ later
  have half := half_pos pos
  have sum (D) (w : ℝ) : D + (w / 2) • X.first + (w / 2) • X.first = D + w • X.first := by module
  obtain ⟨u, later, rest⟩ := rest (fun a => Divisors.add_mem (cv a) (convex_first X half.le)) _ half later
  obtain ⟨q, ⟨-, _, narrow, one⟩, slight, t⟩ := h (cv n) (E n) (E n).2 _ (half_pos half) _ (half_pos u.pos)
  obtain ⟨γ, o⟩ := q.exists_odd u.countable
  obtain ⟨v, next, e, -⟩ := u.exists_mul free o (C.copy γ slight) (half_pos u.pos) (add_halves _).le
  refine ⟨v, later.le.trans next, fun W le 𝓢 Z Z' good => (𝓢.G.anti_right (𝓢.T.prod_mono (SetLike.coe_mono (e ▸ le)) le_rfl)).trans ?_⟩
  obtain ⟨⟨f', f, l, fin⟩, good⟩ := (Finset.forall_mem_insert ..).1 good
  simp only [sum] at rest
  refine (𝓢.length_le free o (u.on.mono (by grind)) ?_).trans ((𝓢.G.closure_left ..).trans_le (rest _ le_rfl 𝓢 good))
  have others (D Z) : (𝓢.row D Z).map (𝓢.T.act (q.copy γ).den) ≤ 𝓢.row (D + (w / 2) • X.first) Z := by
    simpa only [Rule.den_copy, one, ← map_smul S.x, add_comm D] using
      𝓢.T.map_lat (smul_mem_sections₃ γ (sections_mono₂ (first_mono X (half_le_self half.le)) narrow)) D Z
  rw [Finset.iSup_insert, sup_left_comm, Submodule.map_sup]
  refine sup_le ((Rule.GeneratesSectionsModulo.copy γ t).map_le (Divisors.add_mem (cv n) (convex_first X (half_pos half).le)) 𝓢 (fun g m => le_trans ?_ (𝓢.G.closure_mono (le_sup_of_le_left (le_iSup _ n)))) _)
    (le_sup_of_le_left (le_trans (by simp only [Submodule.map_sup, Submodule.map_iSup]; exact sup_le_sup (iSup_mono fun _ => others ..) (iSup₂_mono fun a _ =>
      add_right_comm (D a) (E a) _ ▸ others ..))
      (𝓢.G.le_closure _)))
  revert g m
  rintro _ ⟨_, ⟨a, x, b, y, rfl⟩, rfl⟩
  simpa only [smul_mul', ← map_smul S.x, ← map_smul S.y, sum] using 𝓢.base_le (D := D n + (w / 2 / 2) • X.first) (smul_mem_sections₃ γ x) (B.copy γ y) f f' l
    (ne_top_of_le_ne_top fin (Gauge.mono_left _ (𝓢.T.prod_mono (lat_mono (add_le_add le_rfl (first_mono X (by linarith)))) le_rfl)))

theorem ExchangesWithinBase.forces (h : C.ExchangesWithinBase B) (free : S.IsFree) : ∃ E₀ : B.cone, ∀ ⦃s : C.State⦄ (A : Finset B.cone) ⦃D⦄, IsConvex D → ∀ w > (0 : ℝ), s.Forces fun W =>
    ∀ (𝓢 : S.Scene c) ⦃Z : B.cone → _⦄ ⦃Z'⦄, S.IsFull Z' → (∀ E ∈ A, S.IsFull (Z E) ∧ S.times (B.secs (E + E₀)) (Z E) ≤ Z' ∧ 𝓢.G (𝓢.row (D + w • X.first) (Z E)) ⊥ ≠ ∞) →
      𝓢.G (𝓢.row D Z' ⊔ ⨆ E ∈ A, 𝓢.row (D + E) (Z E)) (𝓢.T.whole W) ≤ 𝓢.G (𝓢.row (D + w • X.first) Z') (𝓢.T.whole s.p.ker) := by
  refine (ExchangesWithinBase.forces_each.{0} (c := c) h free).imp fun E₀ h s A D cv w pos _ later => (h A id (D := fun _ => D) (fun _ => cv) w pos later).imp fun _ =>
    .imp_right fun h W le 𝓢 Z Z' f good => ?_
  simpa only [iSup_const] using! h W le 𝓢 (Z' := fun _ => Z') fun a m => ⟨f, good a m⟩

theorem ExchangesWithinBase.free (h : C.ExchangesWithinBase B) : ∃ E₀ : B.cone, ∀ (𝓢 : S.Scene c) ⦃D⦄, IsConvex D → ∀ E ∈ B.cone, ∀ ⦃Z Z'⦄, S.IsFull Z → S.IsFull Z' →
    S.times (B.secs (E + E₀)) Z ≤ Z' → 𝓢.G (𝓢.row (D + X.first) Z) ⊥ ≠ ∞ → 𝓢.G (𝓢.row (D + E) Z) ⊥ ≤ 𝓢.G (𝓢.row (D + X.first + X.first) Z') ⊥ := by
  refine h.imp fun E₀ h 𝓢 D cv E m Z Z' f f' l fin => ?_
  obtain ⟨q, ⟨null, -⟩, -, t⟩ := h cv E m 1 one_pos 1 one_pos
  rw [one_smul] at t
  rw [← 𝓢.G.map_eq (𝓢.T.injective_act q.den), Submodule.map_bot, ← 𝓢.G.closure_left (𝓢.row _ Z')]
  refine Gauge.mono_left _ ((Rule.GeneratesSectionsModulo.map_le t (Divisors.add_mem cv X.isConvex_first) 𝓢 (Set.forall_mem_image2.2 fun _ x _ y => 𝓢.base_le x y f f' l fin) ⊥).trans ?_)
  simp [null, ideal, Product.prod]

end Contacts

end FormsAsCovers.Summit.Diagonal.Pairing
