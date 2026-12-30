import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.CrossDensity

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes.Cross

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open Tiles (cone)
open scoped ENNReal NNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r k m c : ℕ} {D₀ : S.Excess} {f v G : P → ℝ} {ε : ℝ} {A : Subring F} {s : ℝ≥0} {X : Cross S f} {x : Fˣ}

variable (X x v) in
structure Scalar : Prop where
  central (a : F) : Commute x.1 a
  mem : -v ∈ S.cone ∧ x.1 ∈ S.sec (-v)
  inv : v ∈ S.cone ∧ x⁻¹.1 ∈ S.sec v
  regular : ∃ c : ℕ, -v ≤ c • X.A

namespace Scalar

variable (h : X.Scalar v x) {B : Sheet S r D₀}
include h

theorem pow (n : ℕ) : X.Scalar (n • v) (x ^ n) := by
  have mem {a D} (m : a ∈ S.sec D) : a ^ n ∈ S.sec (n • D) := by
    induction n with
    | zero => simpa using S.one
    | succ n k => rw [pow_succ, succ_nsmul]; exact S.mul k m
  exact ⟨fun a => (h.central a).pow_left n, neg_nsmul v n ▸ ⟨nsmul_mem h.mem.1 n, mem h.mem.2⟩, ⟨nsmul_mem h.inv.1 n, mem h.inv.2⟩,
    let ⟨c, l⟩ := h.regular; ⟨n * c, by rw [mul_smul, ← neg_nsmul]; exact nsmul_le_nsmul_right l n⟩⟩

theorem acts : Acts X.degrees A x := .inr ⟨h.regular.imp fun _ l => S.mono l h.mem.2, fun a _ => h.central a⟩

theorem top_le {E} (l : E ≤ c • (v + X.A)) (k : ℕ) : X.top B G ≤ (X.top B (G - k • E)).comap (B.φ (x ^ (k * c))) :=
  Submodule.map_le_iff_le_comap.1 <| (B.rows.bundle.map_loc _ (h.pow (k * c)).mem.1 (h.pow (k * c)).mem.2 G).trans <| B.rows.bundle.loc_le _ (k * c) <| by
    grw [l]; exact le_of_eq (by module)

theorem nil (l : X.U ≤ c • (v + X.A) ∨ X.z ≤ c • (v + X.A)) (b m) : ∃ j : ℕ, ∀ B : Sheet S r D₀, ∀ G ∈ X.flat, X.top B G ≤ (X.bot B b m G).comap (B.φ (x ^ j)) :=
  l.elim (fun l => ⟨_, fun _ _ _ => (h.top_le l b).trans (Submodule.comap_mono le_sup_left)⟩) fun l => ⟨_, fun _ _ _ => (h.top_le l m).trans (Submodule.comap_mono le_sup_right)⟩

theorem kills (l : X.U ≤ c • (v + X.A)) (W : X.Mean r k m D₀ s) (t : X.degrees.IsTame A) : (W.lat.pair t).hi ≤ (W.lat.pair t).lo.comap (W.lat.φ (x ^ (k * c))) :=
  closure_le_comap <| Gauge.eq_zero _ <| (times_map fun a => ((h.central a).pow_left _).map W.lat.φ).ge.trans <| times_mono le_rfl <|
    Submodule.map_le_iff_le_comap.2 (W.kills fun _ _ => (h.top_le l k).trans (Submodule.comap_mono le_sup_left))

theorem eventually_le (l : ∀ p, 0 < X.U p → 0 < X.z p → min (v p) (X.U p) ≤ c * X.z p) (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ (B : Sheet S r D₀) m, ∀ G ∈ X.flat,
    X.top B (G - j • X.z) ≤ (X.top B G).map (B.φ x) ⊔ X.bot B k m G := by
  obtain ⟨⟨d, low⟩, q, eq⟩ := And.intro h.regular (Nat.exists_eq_add_one_of_ne_zero (show (r + 1) ^ 2 ≠ 0 by simp))
  filter_upwards [eventually_ge_atTop ((q + 1) * ((k + 1) * c))] with j big B m G ⟨t, dom⟩
  obtain ⟨W, e⟩ : ∃ W, W = -v ⊔ ((k • X.A - k • X.U) ⊔ (m • X.A - m • X.z)) := ⟨_, rfl⟩
  have upper : W ≤ (d + k + m) • X.A := e ▸ sup_le (low.trans (X.more (k + m)))
    (sup_le ((sub_le_self _ (nsmul_nonneg X.U_nonneg k)).trans (X.more (d + m))) ((sub_le_self _ (nsmul_nonneg X.z_nonneg m)).trans (X.more (d + k))))
  have lower : -(((k + 1) * c) • X.z) ≤ W := fun p => by
    have a : 0 ≤ X.A p := X.nonneg p
    have z : 0 ≤ X.z p := X.z_nonneg p
    have pos : 0 ≤ c * X.z p := by positivity
    have := k.cast_nonneg (α := ℝ); have := m.cast_nonneg (α := ℝ)
    simp only [e, Pi.sup_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, le_max_iff]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ]
    obtain u | u := le_or_gt (X.U p) 0
    · exact .inr (.inl (by nlinarith))
    obtain w | w := le_or_gt (X.z p) 0
    exacts [.inr (.inr (by nlinarith)), (min_le_iff.1 (l p u w)).imp (fun l => by nlinarith) fun l => .inl (by nlinarith)]
  refine iSup_le fun n => ?_
  have back (E) : t • X.A + G + n • X.A + (r + 1) ^ 2 • W - (W - E) ≤ G + E + (t + n + q * (d + k + m)) • X.A := by
    rw [eq, succ_nsmul, ← add_assoc, add_sub_assoc, sub_sub_cancel]
    grw [upper]; exact le_of_eq (by module)
  refine (B.rows.mono ?_).trans ((B.rows.bundle.skoda₃ (W := W) (E := W - -v) (U := W - (k • X.A - k • X.U)) (V := W - (m • X.A - m • X.z)) (add_mem dom.1 (nsmul_mem X.mem n))
    ((sub_sub_cancel W _).symm ▸ h.mem.1) ((sub_sub_cancel W _).symm ▸ (X.band.smul k).2) ((sub_sub_cancel W _).symm ▸ (X.fibre.smul m).2) (by rw [← sub_sup, ← sub_sup, ← e, sub_self])).trans
    (sup_le_sup (fun w i => ?_) (sup_le_sup (B.rows.bundle.row_le_loc _ (t + n + q * (d + k + m) + k) ((back _).trans_eq (by module)))
      (B.rows.bundle.row_le_loc _ (t + n + q * (d + k + m) + m) ((back _).trans_eq (by module))))))
  · grw [eq, ← lower, ← nsmul_le_nsmul_left X.z_nonneg big]; exact X.more t
  exact ⟨B.φ ↑x⁻¹ w, B.rows.bundle.row_le_loc _ (t + n + q * (d + k + m)) ((add_le_add_left (back _) _).trans_eq (by module)) (B.rows.keeps _ h.inv.1 h.inv.2 ⟨w, i, rfl⟩),
    by simp [← Module.End.mul_apply, ← map_mul]⟩

set_option maxHeartbeats 400000 in
theorem eventually_cone (l : ∀ p, 0 < X.U p → 0 < X.z p → min (v p) (X.U p) ≤ c * X.z p) (t : X.degrees.IsTame A) (k : ℕ) (pos : 0 < ε) : ∀ᶠ m in atTop, ∀ W : X.Mean r k m D₀ s,
    cone (length W.lat.V) (W.lat.φ x) (W.lat.pair t).hi (W.lat.pair t).lo ≤ .ofReal ε := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos s
  obtain ⟨n, le, fills, box, deep⟩ := ((h.eventually_le (r := r) (D₀ := D₀) l k).and ((eventually_fills r D₀ t one_pos).and
    ((X.eventually_box (r := r) (D₀ := D₀) one_pos).and (eventually_ge_atTop k)))).exists
  filter_upwards [eventually_linear δ0 ((|X.width| + 2) * n * n)] with m long W
  have u0 := W.B.rows.pos
  have k0 : (1 : ℝ) ≤ k := Nat.one_le_cast_iff_ne_zero.2 fun e => by simpa [e] using W.pos
  have each (i) : length W.B.V (word (length _) W.B.φ A (W.Z i)) (word (length _) W.B.φ A ((W.Z i).map (W.B.φ x) ⊔ W.Z' i)) ≤ .ofReal (δ * (k * (m * W.B.rows.u))) := by
    have p := W.piece i
    have keeps {Z} (z : Stable X.degrees W.B.φ Z) : (times W.B.φ A Z).map (W.B.φ x) ≤ times W.B.φ A Z :=
      let ⟨_, l⟩ := h.regular; (times_map fun a => (h.central a).map _).ge.trans (times_mono le_rfl (z (S.mono l h.mem.2)))
    have w : X.Piece W.B k m _ _ _ := ⟨p.flat, p.lo, p.le.trans p.hi, le_rfl, (whole (b := k) (m := m) p.flat).stable.1, p.stable.2⟩
    rw [word, word, Gauge.closure_left, Gauge.closure_right, times_sup, times_map fun a => (h.central a).map _]
    refine (Tiles.cone_mono _ (times_mono le_rfl p.hi) (keeps w.stable.1) (keeps p.stable.1) (keeps p.stable.2) (w.finite t).2).trans ?_
    rw [cone, ← times_map fun a => (h.central a).map _, ← times_sup]
    have base : length W.B.V (X.top W.B (W.G i)) (X.bot W.B n n (W.G i)) ≤ .ofReal ((X.width + 1) * (n * (n * W.B.rows.u))) := box n le_rfl W.B.rows.bundle _ p.flat
    have less : X.bot W.B n n (W.G i) ≤ X.bot W.B k n (W.G i) := sup_le_sup_right (X.hi_mono W.B.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg deep) _)) _
    refine (Gauge.anti_right _ (times_mono le_rfl ((less.trans (sup_le (le_sup_of_le_right le_sup_left) (le W.B m _ p.flat))).trans (sup_le_sup_left p.lo _)))).trans <| (Gauge.triangle ..).trans <|
      (add_le_add (fills (B := W.B) le_rfl (whole p.flat)) ((Gauge.sup_self ..).trans_le ((Gauge.anti_right _ (le_times A.one_mem)).trans base))).trans ?_
    grw [le_abs_self X.width, ← ENNReal.ofReal_add (by positivity) (by positivity), ← k0]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right long u0.le])
  refine le_trans ?_ ((Lat.length_pi ..).trans_le ((W.sum_le δ0.le each).trans (ENNReal.ofReal_le_ofReal small.le)))
  have hi : W.lat.hi = Lat.box (V := W.B.V) W.scale W.Z := (Lat.hi_mean _).trans (congrArg _ (funext (W.piece · |>.hi_on)))
  rw [← Lat.span_mean (W.piece · |>.on) W.scale_ne, ← Lat.span_mean (W.piece · |>.on) W.scale_ne]
  refine (Gauge.closure_right ..).ge.trans ((length W.lat.V).mono (word_mono le_rfl hi.le) (Gauge.closure_mono _ ((times_mono (φ := W.lat.φ) le_rfl
    (?_ : _ ≤ W.lat.hi.map (W.lat.φ x) ⊔ W.lat.lo)).trans (times_sup.trans_le
      (sup_le_sup ((times_map fun a => (h.central a).map _).trans_le (Submodule.map_mono (Gauge.le_closure ..))) (Gauge.le_closure ..))))))
  intro w mem
  choose _ p b q e using fun i => Submodule.mem_sup.1 (mem i trivial)
  choose a p eq using p
  exact Submodule.mem_sup.2 ⟨_, ⟨a, hi.ge fun i _ => p i, rfl⟩, b, fun i _ => q i, funext fun i => (congrArg (· + b i) (eq i)).trans (e i)⟩

theorem kernel_pow (l : ∀ p, 0 < X.U p → 0 < X.z p → min (v p) (X.U p) ≤ c * X.z p) (t : X.degrees.IsTame A) (k j : ℕ) (pos : 0 < ε) : ∀ᶠ m in atTop, ∀ W : X.Mean r k m D₀ s,
    (W.lat.pair t).space.dim ((W.lat.pair t).act (W.lat.φ (x ^ j))).ker ≤ ε := by
  refine ((h.pow j).eventually_cone (c := (j + 1) * c) (r := r) (D₀ := D₀) (s := s) (fun p u z => ?_) t k pos).mono fun m small W => ?_
  · have nonneg : 0 ≤ c * X.z p := by positivity
    replace l := l p u z
    simp only [Pi.smul_apply, min_le_iff] at l ⊢
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ] at l ⊢
    exact l.imp (fun l => by nlinarith [j.cast_nonneg (α := ℝ)]) fun l => by nlinarith [j.cast_nonneg (α := ℝ)]
  have ring : W.lat.φ (x ^ j) ∈ (W.lat.pair t).ring := W.lat.mem_ring t (h.pow j).acts
  have := (codim_eq (Pair.map ring)).ge.trans ((codim_le ring).trans (ENNReal.toReal_le_of_le_ofReal pos.le (small W)))
  rwa [sub_self, zero_add, ← Pair.act_eq ring] at this

end Scalar

end FormsAsCovers.Summit.Far.Boxes.Cross
