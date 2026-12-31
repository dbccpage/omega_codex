import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.RegularLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RayRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding PartialClassEmbedding.Test Native LatticeTranslates Subquotient₃
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h p : (convex P).Convex} {A : Native X} {N : ℕ} {δ : ℝ} {m η : ℝ≥0} {Z : Deg h → A.Sub}

theorem IsRegular.lower {dom : H.1 ∈ Deg h} (k : IsRegular N δ m η dom Z) (first : H.1 ∈ Deg p) (second : p.1 ∈ Deg h) (le : p.1 ≤ h.1) (pos : 0 ≤ δ) :
    IsRegular N δ m η first (Z <| lift second ·) := ⟨⟨fun a b => @k.maps (lift second a) (lift second b), fun _ => k.finite _⟩, k.fair, k.later,
  fun n i => le_trans (Gauge.mono_left _ (k.mono (c := lift dom ((n : ℝ) • (convex P).polar H) + δ • (convex P).polar h)
    (add_le_add (le_refl ((n : ℝ) • H.1)) (smul_le_smul_of_nonneg_left le pos)))) (k.margin n i), k.bounded⟩

theorem nearlyRegular_of_rounding_rows (dom : H.1 ∈ Deg h) (k : A.Lattice Z) {E : (X.self.all.axes h).Mod A.R} {f e c} (r : Rounds (ρ := (A.action h).hom) 0 Z e E f)
    (rows : ∀ n ≤ N, LatticeTranslates.Row Z η f (lift dom (n • (convex P).polar H) + c)) :
    IsNearlyRegularLattice (X.self.all.axes H) (A.action H).hom N (fun D => Z (lift dom D + c)) (2 ^ (d + 1) * (3 * d + 5) * η) := by
  obtain ⟨F, g, hl, twist⟩ := exists_twisted r c
  have first {n : ℕ} (l : n ≤ 0) := @twist Z η (n • (X.self.all.axes h).h) (by simpa [Nat.le_zero.1 l] using rows 0 N.zero_le)
  let s := Summit.Model.Shift.refl X.self
  obtain ⟨_, _, o, -⟩ := exists_push (b := N) (s.proper (H := H) dom).axes (N := (Z <| · + c)) (δ := η) (f := g)
    ⟨r.1, fun a => hl a ▸ r.high _, fun _ l => (first l).neg, fun _ l => (first l).pos, fun _ l => (first l).inj, fun _ l => (first l).le, fun _ l => (first l).ge⟩ fun n l => twist _ (rows n l)
  have same (x) : s.ring x = x := funext fun n => (UltraPower.mk_surjective late (x n)).elim fun z e => (congrArg (UltraPower.map late (.id X.F)) e.symm).trans (Eq.trans (by simp) e)
  have eq : (A.action h).hom.comp (s.proper (H := H) dom).axes.ring = (A.action H).hom := IsAction.ext _ fun _ x k =>
    ((congrArg (A.action h).hom ((s.map dom).alg_of k)).trans (IsAction.hom_of _ ((s.map dom).mem k))).trans (congrArg (A.y.comp X.self.fn) (same x))
  have lattice : A.Lattice fun D => Z (lift dom D + c) := ⟨fun a b => @(k.twist c).maps (lift dom a) (lift dom b), fun _ => k.finite _⟩
  exact eq ▸ o.isNearlyRegularLattice_of_rounds (eq.symm ▸ lattice.keeps)

local notation "𝐩" => Tests.Space.polar

set_option maxHeartbeats 800000 in
variable (d) in
theorem eventually_regular : ∀ᶠ o : ℕ in atTop, ∀ K N : ℕ, ∃ C : ℝ≥0, ∀ᶠ J in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {T δ m η Z x}
    (dom : H.1 ∈ Deg h) {c : Deg h} {θ : ℝ}, A.Tame T J δ m η Z x → IsConvex (h.1 - H.1) → H.1 ∈ Set.Icc 0 h.1 → Ahead (X.self.all.rich h) K c → c.1 ≤ K • h.1 → 0 < θ → 2 * d * θ ≤ 1 →
      2 * d * θ * m ≤ η → IsRegular N θ m (C * η) dom fun D => Z (D + (o • 𝐩 h + c) + (3 * d : ℝ) • 𝐩 h) := (eventually_inner d).mono fun o inner K N => by
  obtain ⟨C, -, inner⟩ := inner (K + (more d N + 3 * d) + 1)
  refine ⟨2 ^ (d + 1) * (3 * d + 5) * C + (1 + C), (eventually_ge_atTop (C + (N + o + K + 3 * d))).mono fun J far P _ X H h A T δ m η Z x dom c θ k cv le ahead under pos small thin => ?_⟩
  obtain ⟨E, f, rounds, -⟩ := k.has; have lattice := k.twist ((3 * d : ℝ) • 𝐩 h); have lt : N < more d N := lt_more
  have one : θ ≤ 1 := (le_mul_of_one_le_left pos.le (by norm_cast; have := NeZero.pos d; omega)).trans small
  replace inner (n : ℕ) (l : n ≤ more d N + 3 * d) (t : ℝ) (u : t ∈ Set.Icc 0 1) := inner ⟨X.self.all.rich h, ⟨A.R⟩⟩ (c := lift dom (n • 𝐩 H) + c + t • 𝐩 h) (rounds.mono (by omega) le_rfl) lattice.keeps
    ⟨Divisors.add_mem (Divisors.add_mem (nsmul_mem H.2 n) ahead.1) (Divisors.smul_mem u.1 h.2), Set.mem_of_eq_of_mem (s := (X.self.all.rich h).nef)
      (y := K • 𝐩 h - c + n • (𝐩 h - lift dom (𝐩 H)) + ((more d N + 3 * d : ℕ) - n + (1 - t) : ℝ) • 𝐩 h) (by rw [map_nsmul, show (X.self.all.axes h).h = 𝐩 h from rfl]; module)
        (Divisors.add_mem (Divisors.add_mem ahead.2 (nsmul_mem (show _ ∈ (convex P).Convex from cv) n)) (Divisors.smul_mem (add_nonneg (sub_nonneg.2 (Nat.cast_le.2 l)) (sub_nonneg.2 u.2)) h.2))⟩
  have size (n : ℕ) (l : n ≤ N) : 𝔤 (Z (lift dom ((n : ℝ) • 𝐩 H) + (o • 𝐩 h + c) + (3 * d : ℝ) • 𝐩 h)) ⊥ ≤ m := (Gauge.mono_left _ (k.mono (by
    change (n : ℝ) • H.1 + (o • h.1 + c.1) + (3 * d : ℝ) • h.1 ≤ (J : ℝ) • h.1
    grw [le.2, under, ← smul_le_smul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (by omega : n + o + K + 3 * d ≤ J)) (le.1.trans le.2)]; exact le_of_eq (by module)))).trans k.bounded
  have fair (j : ℕ) (l : j ≤ 3 * d) := (nearlyRegular_of_rounding_rows (N := more d N) (c := lift dom (j • 𝐩 H) + (o • 𝐩 h + c)) dom lattice (rounds.mono J.zero_le le_rfl) fun n i =>
    (congrArg (LatticeTranslates.Row _ _ f) (by simp only [map_nsmul, show (X.self.all.axes h).h = 𝐩 h from rfl]; module)).mp (inner (n + j) (add_le_add i l) 0 (by simp)).row).mono le_rfl
      ((mul_assoc ..).ge.trans (mul_le_mul_left (le_self_add (b := 1 + (C : ℝ≥0))) η))
  refine ⟨lattice.twist _, by simpa using (fair 0 (by simp)).mono lt.le le_rfl, ?_, fun n i => ?_, size N le_rfl⟩
  · exact (congrArg (IsNearlyRegularLattice _ _ _ · _) (funext fun D => congrArg Z (by simp only [map_add, map_smul, map_nsmul]; module))).mp (fair (3 * d) le_rfl)
  replace i := (Finset.mem_Icc.1 i).2; replace size := size n i
  have growth := (inner n (by omega) θ ⟨pos.le, one⟩).growth pos small
  rw [show (X.self.all.axes h).h = 𝐩 h from rfl, show o • 𝐩 h + (lift dom (n • 𝐩 H) + c + θ • 𝐩 h) = lift dom ((n : ℝ) • 𝐩 H) + (o • 𝐩 h + c) + θ • 𝐩 h by
    simp only [map_smul, map_nsmul]; module, add_sub_cancel_right] at growth
  rw [add_right_comm _ (θ • 𝐩 h)]
  generalize lift dom ((n : ℝ) • 𝐩 H) + (o • 𝐩 h + c) = a at *
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.coe_ne_top size) ((Gauge.add_of_le _ (lattice.mono (a := a) (c := a + θ • 𝐩 h)
    (le_add_of_nonneg_right (smul_nonneg pos.le (le.1.trans le.2)))) bot_le).trans_le (growth.trans ?_))
  rw [add_comm 1, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_one_mul, add_right_comm]; refine add_le_add ?_ le_rfl
  grw [size, ← ENNReal.ofReal_coe_nnreal (p := m), ← ENNReal.ofReal_mul (by positivity), thin, ← le_add_self (a := 1 + (C : ℝ≥0))]; simp [add_mul]

theorem top_le {T x n} {y : ℝ≥0∞} (k : A.Tame T N δ m η Z x) (L : A.Limit) (big : X.IsBig h) (keeps : ∀ D, L.Keeps (Z D)) (pos : 0 < δ) (far : n + 3 * d ≤ N) {W}
    (sub : L.hull (Z (d • 𝐩 h)) ((n + 2 * d : ℝ) • h.1) ≤ W) (size : 𝔤 W ⊥ ≤ lengths Z n + y) : 𝔤 W (L.lim (Z ((n + 3 * d : ℝ) • 𝐩 h))) ≤ ↑(((d + 2) ^ N + 1) * η) + y + η := by
  have fin := ne_top_of_le_ne_top ENNReal.coe_ne_top ((L.gauge_bot _).trans ((Gauge.mono_left _ le_rfl).trans (ENNReal.coe_toNNReal (k.finite ((n + 3 * d + δ) • 𝐩 h))).ge))
  have inside : L.hull (Z (d • 𝐩 h)) ((n + 2 * d : ℝ) • h.1) ≤ (𝔤).closure (L.lim (Z ((n + 3 * d + δ) • 𝐩 h))) := by
    simpa using k.hull_le L big (t := n + 2 * d) (θ := n + 3 * d + δ) 0 (by linarith only [pos])
  grw [lengths, ENNReal.coe_toNNReal (k.finite _), k.len_le L big keeps pos.le far, ← Gauge.add_of_le _ sub bot_le, add_right_comm] at size
  have last := k.margin (n + 3 * d) (Finset.mem_Icc.2 ⟨by have := NeZero.pos d; omega, far⟩); push_cast at last
  exact (Gauge.triangle ..).trans (add_le_add (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin ((Gauge.mono_left _ inside).trans_eq (Gauge.closure_left ..))) size)
    (((Gauge.mono_left _ inside).trans_eq (Gauge.closure_left ..)).trans ((L.gauge ..).trans last)))

set_option maxHeartbeats 800000 in
variable (d) in
theorem eventually_near : ∀ᶠ o : ℕ in atTop, ∀ K : ℕ, ∀ᶠ J in atTop, ∃ C : ℝ≥0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {h : (convex P).Convex} {A : Native X} {T δ m η Z x}
    (L : A.Limit) {W : (P → ℝ) → L.host.Sub} {c : Deg h}, A.Tame T J δ m η Z x → T.IsPlain → X.IsBig h → (∀ D, L.Keeps (Z D)) → 0 < δ → 0 < η →
      (∀ ⦃D E⦄, ∀ s ∈ X.self.wideSec (E - D), W D ≤ (W E).comap (L.w s)) → Ahead (X.self.all.rich h) K c → letI Y := L.lim (Z (o • 𝐩 h + c + (3 * d : ℝ) • 𝐩 h))
        𝔤 (W (o • h.1 + c.1)) Y ≤ (d + 1) * 𝔤 (W ((o + K + 1) • h.1)) (L.lim (Z ((o + K + 1) • 𝐩 h + (3 * d : ℝ) • 𝐩 h))) + ↑(C * η) ∧
          𝔤 Y (L.hull (Z (d • 𝐩 h)) (o • h.1 + c.1 + (2 * d : ℝ) • h.1)) ≤ ↑(C * η) := (eventually_inner d).mono fun o inner K => by
  obtain ⟨C, -, inner⟩ := inner K
  filter_upwards [eventually_ge_atTop (after d 3 C + next d C + next d (next d C) + 3 * d + (o + K + 1))] with J far
  let e : ℝ≥0 := (d + 2) ^ J + 1
  obtain ⟨D, l₁, l₂⟩ := ((eventually_ge_atTop (C * (next d C * next d (next d C)) : ℝ≥0)).and
    (eventually_ge_atTop ((d + 1) * e + C * (next d C * (after d 2 C * after d 3 C + 1) + e)))).exists
  refine ⟨D, fun {P _ X h A T δ m η Z x} L W c k plain big keeps pδ pη wide ahead => ?_⟩
  have lattice := k.twist ((3 * d : ℝ) • 𝐩 h)
  generalize eq : o + K + 1 = n at *
  have deg : n • (X.self.all.axes h).h + (3 * d : ℝ) • 𝐩 h = (n + 3 * d : ℝ) • 𝐩 h := by rw [show (X.self.all.axes h).h = 𝐩 h from rfl]; module
  have deg' : n • h.1 + (2 * d : ℝ) • h.1 = (n + 2 * d : ℝ) • h.1 := by module
  constructor
  · obtain ⟨_, _, rounds, -⟩ := L.tends.has (b := C) plain lattice (fun _ => keeps _ _ le_rfl) (k.has.mono (by omega) le_rfl)
    have one : PartialClassEmbedding.Keeps (X.self.all.deg h) ((IsAction.of L.w).res (X.self.constantSectionMap h)).hom fun D => L.lim (Z (D + (3 * d : ℝ) • 𝐩 h)) := fun a b s j => by
      rw [IsAction.hom_eq _ j]; exact L.maps (s := fun _ => X.self.fn (X.self.all.value s)) fun _ => lattice.maps _ (Tests.Filtration.value_mem j)
    have two : PartialClassEmbedding.Keeps (X.self.all.deg h) ((IsAction.of L.w).res (X.self.constantSectionMap h)).hom fun D : Deg h => W D.1 := fun a b s j => by
      rw [IsAction.hom_eq _ j]; exact wide (D := a.1) (E := b.1) _ ((X.self.constantSectionMap h).mem (Tests.Filtration.value_mem j))
    have := (inner ⟨X.self.all.rich h, ⟨L.R⟩⟩ (c := c) rounds one ahead).le two
    exact this.trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 (le_of_eq_of_le (by ring) (mul_le_mul_left l₁ η))))
  obtain ⟨_, _, rounds, -⟩ := k.has_hull (b := C) L big keeps plain pδ (by omega)
  change 𝔤 _ (L.hull _ ((o • 𝐩 h + c).1 + _)) ≤ _
  have wide (U : A.Sub) (E : P → ℝ) : PartialClassEmbedding.Keeps (X.self.all.deg h) ((IsAction.of L.w).res (termMap X h)).hom fun D : Deg h => L.hull U (D.1 + E) := fun a b s j => by
    rw [IsAction.hom_eq _ j]
    exact spanned_mul fun _ i => Summit.Model.Over.wideSec_mono (le_of_eq (show b.1 - a.1 + (a.1 + E) = b.1 + E by abel))
      (Summit.Model.Over.mul_mem_wideSec ((termMap X h).mem (Tests.Filtration.value_mem j)) i)
  replace inner := inner ⟨X.self.all.rich h, ⟨L.R⟩⟩ (c := c) rounds (wide _ _) ahead
  rw [show (X.self.all.axes h).h = 𝐩 h from rfl] at inner
  generalize o • 𝐩 h + c = a at inner
  have top : 𝔤 (L.hull (Z (a + (3 * d : ℝ) • 𝐩 h)) (n • h.1 + -a.1)) (L.hull (Z (d • 𝐩 h)) (n • h.1 + (2 * d : ℝ) • h.1)) ≤ ↑(e * η) := by
    have := L.hull_le big k.toLattice (a + (3 * d : ℝ) • 𝐩 h) (n • 𝐩 h + -a) pδ
    rw [show n • 𝐩 h + -a + (a + (3 * d : ℝ) • 𝐩 h) + δ • 𝐩 h = (n + 3 * d + δ) • 𝐩 h by module] at this
    rw [deg']; exact ((Gauge.mono_left _ this).trans_eq (Gauge.closure_left ..)).trans (Tame.close (k := k) (L := L) (n := n) (by omega))
  have := (inner.le (wide (Z (a + (3 * d : ℝ) • 𝐩 h)) (-a.1))).trans (add_le_add (mul_le_mul_right top _) le_rfl)
  exact le_trans (Gauge.mono_left _ (le_spanned L (add_neg_cancel a.1).ge)) (this.trans (by grw [← l₂]; simp only [e]; push_cast; exact le_of_eq (by ring)))

end FormsAsCovers.Summit.Far.Slow
