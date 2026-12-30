import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeHull

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology PartialClassEmbedding PartialClassEmbedding.Test LatticeTranslates Tests.Filtration
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {h : (convex P).Convex} {A : Native X} {Z Γ : Deg h → A.Sub} {T : Test (X.self.all.axes h)} {b n N K : ℕ}
  {δ θ t x : ℝ} {m η : ℝ≥0} {H E g : Deg h} {U : P → ℝ}

local notation "𝐡" => Tests.Space.polar h

variable (X) in
def Shrinks (U D : P → ℝ) (θ : ℝ) : Prop := ∀ ⦃R⦄, IsConvex R → 0 ≤ R → ∃ u, IsUnit u ∧ ∀ s ∈ X.self.wideSec (U + R), u * s ∈ X.self.wideSec ((1 + θ) • (D + R))

namespace Native

variable (A) in
structure Tame (T : Test (X.self.all.axes h)) (N : ℕ) (δ : ℝ) (m η : ℝ≥0) (Z : Deg h → A.Sub) (x : ℝ) : Prop extends A.Lattice Z where
  fair : IsNearlyRegularLattice (X.self.all.axes h) (A.action h).hom N Z η
  has : T.Has (A.action h).hom N (fun D => Z (D + (3 * d : ℝ) • 𝐡)) η x
  margin : ∀ n ∈ Finset.Icc 1 N, 𝔤 (Z ((n + δ) • 𝐡)) (Z ((n : ℝ) • 𝐡)) ≤ η
  bounded : 𝔤 (Z ((N : ℝ) • 𝐡)) ⊥ ≤ m

omit [NeZero d] in
theorem Lattice.mono (k : A.Lattice Z) {a c : Deg h} (l : a.1 ≤ c.1) : Z a ≤ Z c := by simpa [Module.End.one_eq_id] using k.maps (a := a) (b := c) 1 (X.self.all.one (sub_nonneg.2 l))

omit [NeZero d] in
theorem Lattice.twist (k : A.Lattice Z) (g) : A.Lattice fun D => Z (D + g) := ⟨fun _ _ s m => k.maps s (by rwa [add_sub_add_right_eq_sub]), fun _ => k.finite _⟩

omit [NeZero d] in
theorem Tame.shorten (k : A.Tame T N δ m η Z x) (up : 0 ≤ h.1) (le : K ≤ N) : A.Tame T K δ m η Z x := ⟨k.1, k.fair.mono le le_rfl, k.has.mono le le_rfl,
  fun n o => k.margin n (Finset.Icc_subset_Icc_right le o), (Gauge.mono_left _ (k.mono (smul_le_smul_of_nonneg_right (Nat.cast_le.2 le) up))).trans k.bounded⟩

namespace Limit
variable (L : A.Limit)

theorem hull_gap {V D} {a : Deg h} (pos : 0 < δ) (small : 2 * d * δ ≤ 1) (above : IsConvex (a - 𝐡).1) (le : a.1 ≤ D) (size : 𝔤 (L.hull V a) ⊥ ≤ m)
    (short : 𝔤 (L.hull V D) ⊥ ≤ 𝔤 (L.hull V (a + δ • h.1)) ⊥) : 𝔤 (L.hull V D) (L.hull V a) ≤ .ofReal (2 * d * δ * m) := by
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (by simp) size) ?_
  rw [Gauge.add_of_le _ (spanned_mono le) bot_le, ENNReal.ofReal_mul' m.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  grw [short, L.hull_growth pos small above, ENNReal.ofReal_add_le, ENNReal.ofReal_one, one_add_mul, add_comm, ← size]

variable (H E U Z g) in
def fat (a : ℝ × ℝ) : L.host.Sub :=
  plus (L.lim <| Z ·) (a.1 • H + a.2 • E + ((3 * d : ℝ) • 𝐡 - g)) ⊔ L.hull (Z (d • 𝐡)) (a.1 • H.1 + a.2 • E.1 + (U + (2 * d : ℝ) • E.1 - g.1))

theorem wide_enlargement (big : X.IsBig h) (k : A.Lattice Z) : L.Wide H E (L.fat Z H E g U) := by
  have deg (a b : ℝ × ℝ) (D : P → ℝ) : (b.1 - a.1) • H.1 + (b.2 - a.2) • E.1 = b.1 • H.1 + b.2 • E.1 + D - (a.1 • H.1 + a.2 • E.1 + D) := by module
  exact .sup (fun a b s m => (IsAction.keeps _).1 ((L.isLimit k).keeps_wide big) s (Model.Over.wideSec_mono (deg a b _).le m))
    fun a b s m => spanned_keeps (Model.Over.wideSec_mono (deg a b _).le m)

theorem map_enlargement_le {π : Module.End A.R A.N} {f : Module.End L.R L.N} (comm : ∀ s, Commute f (L.w s)) (e : ∀ Z, (L.lim Z).map f = L.lim (Z.map π)) (le : ∀ D, (Z D).map π ≤ Γ D) (a) :
    (L.fat Z H E g U a).map f ≤ L.fat Γ H E g U a := (Submodule.map_sup ..).trans_le <| sup_le_sup (le_iInf₂ fun _ p => (Submodule.map_mono (plus_le _ _ p)).trans
  (PartialClassEmbedding.map_closure (Gauge.eq_zero _ ((e _).trans_le (L.mono (le _)))))) ((L.map_hull comm e).trans_le (L.hull_mono (le _)))

end Limit

namespace Tame
variable (k : A.Tame T N δ m η Z x) (L : A.Limit) (big : X.IsBig h)
include k big

local notation "Λ" => L.hull (Z (d • 𝐡))

theorem hull_le (g : Deg h) (l : t + d < θ) : Λ (t • h.1 - g.1) ≤ (𝔤).closure (L.lim (Z (θ • 𝐡 - g))) := by
  convert L.hull_le big k.toLattice (d • 𝐡) (t • 𝐡 - g) (sub_pos.2 l) using 4 <;> first | rfl | module

theorem size (up : 0 ≤ g.1) (l : t + d < N) : 𝔤 (Λ (t • h.1 - g.1)) ⊥ ≤ m := by
  grw [k.hull_le L big g l, Gauge.closure_left, L.gauge_bot, k.mono (c := (N : ℝ) • 𝐡) (sub_le_self _ up), k.bounded]

omit big in
theorem close (l : n + 3 * d ≤ N) : 𝔤 (L.lim (Z ((n + 3 * d + δ) • 𝐡))) (Λ ((n + 2 * d : ℝ) • h.1)) ≤ ↑(((d + 2) ^ N + 1) * η) := by
  have a := (L.gauge ..).trans (k.margin (n + 3 * d) (by have := NeZero.pos d; grind))
  have c := L.le_hull k.toLattice (n := n + 2 * d) k.fair (by lia)
  rw [show (n + 2 * d) • 𝐡 + d • 𝐡 = (n + 3 * d : ℝ) • 𝐡 by module, show (n + 2 * d) • h.1 = (n + 2 * d : ℝ) • h.1 by module] at c
  push_cast at a ⊢
  grw [Gauge.triangle _ _ (L.lim (Z ((n + 3 * d : ℝ) • 𝐡))), a, c, add_one_mul, add_comm]
  gcongr; exacts [le_add_left one_le_two, by lia]

theorem len_le (keeps : ∀ D, L.Keeps (Z D)) (pos : 0 ≤ δ) (l : n + 3 * d ≤ N) : 𝔤 (Z ((n + 3 * d : ℝ) • 𝐡)) ⊥ ≤ ↑(((d + 2) ^ N + 1) * η) + 𝔤 (Λ ((n + 2 * d : ℝ) • h.1)) ⊥ := by
  grw [k.mono (a := (n + 3 * d : ℝ) • 𝐡) (c := (n + 3 * d + δ) • 𝐡) (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right pos) big.nonneg),
    keeps _ _ le_rfl, ← k.close L l]
  exact Gauge.triangle ..

theorem margins (pos : 0 < θ) (small : 4 * d * θ ≤ 1) (l : K + 3 * d + 2 ≤ N) {m' e : ℝ≥0} (bound : m ≤ m' * e) (thin : 4 * d * θ * m ≤ e) :
    Margins X.self.wide L.w (L.lim (Z (d • 𝐡))) h (2 * d) θ K m' e := by
  have one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  have size {t : ℝ} (o : t ≤ K + 2 * d + θ) := k.size L big (g := 0) (t := t) le_rfl (by have := Nat.cast_le (α := ℝ) |>.2 l; push_cast at this; nlinarith)
  simp only [Submodule.coe_zero, sub_zero] at size
  refine ⟨(size le_rfl).trans (mod_cast bound), fun {n} o => (L.hull_gap (a := (n + 2 * d - θ) • 𝐡) (D := (n + 2 * d + θ) • h.1) (δ := 2 * θ) (by positivity) (by linarith)
    (Model.isConvex_add (a := 0) convex_zero (c := n + 2 * d - θ - 1) (by nlinarith [n.cast_nonneg (α := ℝ)]) (by module)) (smul_le_smul_of_nonneg_right (by linarith) big.nonneg)
    (size (by linarith [Nat.cast_le (α := ℝ) |>.2 o])) (Gauge.mono_left _ (spanned_mono (le_of_eq (by change _ = (n + 2 * d - θ) • h.1 + _; module))))).trans
      (ENNReal.ofReal_le_of_le_toReal (by rw [ENNReal.coe_toReal]; linarith))⟩

theorem has_hull (keeps : ∀ D, L.Keeps (Z D)) (plain : T.IsPlain) (pos : 0 < δ) (l : after d 3 b + next d b + 3 * d ≤ N) : T.Has ((IsAction.of L.w).res (termMap X h)).hom b (fun D => Λ (D + (2 * d : ℝ) • h.1))
    (next d b * (after d 2 b * (after d 3 b * η) + η) + ((d + 2) ^ N + 1) * η) x := by
  refine (L.has_plus big (k.twist _) (fun _ => keeps _) plain (k.has.mono (by omega) le_rfl) pos fun n o => ?_).near fun n o => ⟨?_, (Gauge.eq_zero _ (le_iInf₂ fun θ p => ?_)).trans_le bot_le⟩
  · convert k.margin (n + 3 * d) (Finset.mem_Icc.2 (by have := NeZero.pos d; omega)) using 3 <;> push_cast <;> module
  · grw [plus_le _ _ pos, Gauge.closure_left]
    convert k.close L (n := n) (by have := lt_next (d := d) b; omega) using 2 <;> congr 1
    exacts [congrArg Z (by change n • 𝐡 + _ + _ = _; module), by change n • h.1 + _ = _; module]
  convert k.hull_le L big 0 (t := n + 2 * d) (θ := n + 3 * d + θ) (by linarith) using 2
  exacts [by change n • h.1 + _ = _ - 0; module, congrArg _ (congrArg Z (by change n • 𝐡 + _ + _ = _; module))]

theorem enlargement_small {c : ℝ} (eq : H + E = 𝐡) (cv : IsConvex H.1 ∧ IsConvex E.1 ∧ IsConvex (E - g).1) (up : 0 ≤ H.1 ∧ 0 ≤ g.1 ∧ g.1 ≤ E.1) (pos : 0 < θ) (small : 4 * d * θ ≤ 1)
    (le : (2 * d : ℝ) • H.1 ≤ U) (shrinks : Shrinks X U ((2 * d + θ) • H.1) (θ / N)) (z : 0 ≤ t) (lt : t + 3 * d < c) (far : c ≤ N) :
    𝔤 (L.fat Z H E g U (t, t)) (L.lim (Z (c • 𝐡 - g))) ≤ .ofReal (4 * d * θ * m) := by
  have one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  have sum : h.1 = H.1 + E.1 := congrArg Subtype.val eq.symm
  obtain ⟨pH, pg, under⟩ := up
  have pE := pg.trans under
  refine (Gauge.sup_le_add ..).trans (add_le_of_nonpos_of_le (Gauge.le_closure_iff _ |>.1 ((plus_le _ _ (sub_pos.2 lt)).trans (by
    rw [← smul_add, eq]; exact le_of_eq (by congr 3; module)))).le ?_)
  grw [← Gauge.closure_right, ← k.hull_le L big g (t := t + 2 * d) (by linarith), show 4 * d * θ = 2 * d * (2 * θ) by ring]
  have rest : 0 ≤ t + 2 * d - 2 := by linarith
  obtain ⟨R, eR⟩ : ∃ R, R = t • H.1 + (t + 2 * d - 2) • E.1 + E.1 + (E.1 - g.1) := ⟨_, rfl⟩
  have old : (t + 2 * d) • h.1 - g.1 = (2 * d : ℝ) • H.1 + R := by rw [eR, congrArg ((t + 2 * d) • ·) sum]; module
  rw [show (t, t).1 • H.1 + (t, t).2 • E.1 + (U + (2 * d : ℝ) • E.1 - g.1) = U + R by rw [eR]; module]
  obtain ⟨u, unit, into⟩ := shrinks (R := R) (eR ▸ Divisors.add_mem (Divisors.add_mem (Divisors.add_mem (Divisors.smul_mem z cv.1) (Divisors.smul_mem rest cv.2.1)) cv.2.1) cv.2.2)
    (eR ▸ add_nonneg (add_nonneg (add_nonneg (smul_nonneg z pH) (smul_nonneg rest pE)) pE) (sub_nonneg.2 under))
  refine L.hull_gap (a := (t + 2 * d) • 𝐡 - g) (by positivity) (by linarith) ?_ (old.trans_le (add_le_add le le_rfl)) (k.size L big pg (by linarith)) ?_
  · exact Model.isConvex_add (a := H + (E - g)) (Divisors.add_mem cv.1 cv.2.2) rest (by rw [← eq]; module)
  rw [← Gauge.map_eq _ ((Module.End.isUnit_iff _).1 (unit.map L.w)).1, Submodule.map_bot]
  refine Gauge.mono_left _ ((Submodule.map_le_iff_le_comap.2 (spanned_mul into)).trans (spanned_mono fun p => ?_))
  have pN : (0 : ℝ) < N := by linarith
  obtain ⟨a, b, e, f, i⟩ := And.intro (congrFun old p) (And.intro (congrFun sum p) (And.intro (pH p) (And.intro (pg p) (pE p))))
  change (1 + θ / N) * ((2 * d + θ) * H.1 p + R p) ≤ (t + 2 * d) * h.1 p - g.1 p + 2 * θ * h.1 p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a b e f i
  have top : (2 * d + θ) * H.1 p + R p ≤ N * h.1 p := by nlinarith [mul_nonneg (show 0 ≤ N - t - 2 * d - θ by nlinarith) (add_nonneg e i), mul_nonneg pos.le i]
  replace top := mul_le_mul_of_nonneg_left top (div_pos pos pN).le
  rw [← mul_assoc, div_mul_cancel₀ _ pN.ne'] at top
  nlinarith [mul_nonneg pos.le i]

end Tame

end Native

end FormsAsCovers.Summit.Diagonal
