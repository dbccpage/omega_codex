import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.PartialFractions
noncomputable section
open Filter Topology Polynomial
namespace ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
variable {k Y : Type} [NontriviallyNormedField k] [TopologicalSpace Y] {Ω : Y → Type} [∀ y, NormedField (Ω y)] [∀ y, NormedAlgebra k (Ω y)]
  [∀ y, IsUltrametricDist (Ω y)] {u s : ∀ y, Ω y} {r : ℝ} {V : Set Y} {A Q : k[X]}

variable (u s r) in
def Good (A Q : k[X]) (y : Y) : Prop := aeval (u y) Q ≠ 0 ∧ ‖fr u A Q y - s y‖ < r

section
variable (cont : ∀ P : k[X], Continuous fun y => ‖aeval (u y) P‖)
include cont

theorem perturb (r0 : 0 < r) (c : IsCompact V) (h : ∀ y ∈ V, Good u s r A Q y) :
    ∃ δ > 0, ∀ y ∈ V, ∀ a q, ‖a - aeval (u y) A‖ < δ → ‖q - aeval (u y) Q‖ < δ → q ≠ 0 ∧ ‖a / q - s y‖ < r := by
  obtain ⟨δ, d0, H⟩ := c.exists_forall_le' (a := 0) (f := fun y => min ‖aeval (u y) Q‖ (min (r * ‖aeval (u y) Q‖) (r * ‖aeval (u y) Q‖ ^ 2 / (‖aeval (u y) A‖ + 1))))
    ((cont Q).min (((cont Q).const_mul r).min ((((cont Q).fun_pow 2).const_mul r).div₀ ((cont A).add_const 1) fun _ => by positivity))).continuousOn
    fun y m => by have := (h y m).1; positivity
  refine ⟨δ, d0, fun y m a q ha hq => ?_⟩
  obtain ⟨Q0, g⟩ := h y m
  replace H := H y m
  rw [le_min_iff, le_min_iff, le_div_iff₀ (by positivity)] at H
  unfold fr at g
  generalize aeval (u y) Q = Q, aeval (u y) A = A at Q0 g H ha hq
  have n0 := norm_pos_iff.2 Q0
  have e : ‖q‖ = ‖Q‖ := by simpa [hq.le.trans H.1] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hq.trans_le H.1).ne
  have q0 : q ≠ 0 := norm_pos_iff.1 (e ▸ n0)
  refine ⟨q0, ?_⟩
  rw [show a / q - s y = (a - A) / q - (q - Q) * A / (q * Q) + (A / Q - s y) by field_simp; ring]
  refine ult (usub ?_ ?_) g <;> simp only [norm_div, norm_mul, e] <;> rw [div_lt_iff₀ (by positivity)]
  exacts [ha.trans_le H.2.1, by nlinarith only [H.2.2, hq, d0, norm_nonneg A]]

theorem Good.ev {A' Q' : k[X]} {y} (h : Good u s r A Q y) (h' : Good u s r A' Q' y) : ∀ᶠ z in 𝓝 y, Good u s r A' Q' z → Good u s r A Q z := by
  have e (z) (g : Good u s r A' Q' z) (n : aeval (u z) Q ≠ 0) : ‖fr u A Q z - s z‖ < r ↔ ‖aeval (u z) (A * Q' - Q * A')‖ < r * ‖aeval (u z) (Q * Q')‖ := by
    rw [near_iff (y := fr u A Q z - fr u A' Q' z) (by simpa using g.2), div_sub_div _ _ n g.1, norm_div, div_lt_iff₀ (by simp [n, g.1])]; simp
  filter_upwards [(cont Q).continuousAt.eventually_ne (norm_ne_zero_iff.2 h.1),
    (cont _).continuousAt.eventually_lt ((cont _).const_mul r).continuousAt ((e y h' h.1).1 h.2)] with z a b g
  rw [norm_ne_zero_iff] at a
  exact ⟨a, (e z g a).2 b⟩

theorem glue_apart (r0 : 0 < r) (c : IsCompact V) {F G A' Q' : k[X]} (ne : ∀ y ∈ V, ‖aeval (u y) F‖ ≠ ‖aeval (u y) G‖)
    (h : ∀ y ∈ V, ‖aeval (u y) F‖ ≤ ‖aeval (u y) G‖ → Good u s r A Q y) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ V, ‖aeval (u y) F‖ ≤ ‖aeval (u y) G‖ → Good u s r (G ^ n * A + F ^ n * A') (G ^ n * Q + F ^ n * Q') y := by
  replace c := c.inter_right (isClosed_le (cont F) (cont G))
  obtain ⟨δ, d0, H⟩ := perturb cont r0 c fun y m => h y m.1 m.2
  have G0 (y m l) := (norm_nonneg _).trans_lt ((ne y m).lt_of_le l)
  have E (P) := ev_pow c (fun y m => (cont F).continuousAt.div₀ (cont G).continuousAt (G0 y m.1 m.2).ne') (fun _ _ => (cont P).continuousAt)
    (fun _ => by positivity) (fun y m => (div_lt_one (G0 y m.1 m.2)).2 ((ne y m.1).lt_of_le m.2)) d0
  filter_upwards [E A', E Q'] with n a b y m l
  have g := norm_pos_iff.1 (G0 y m l)
  have e (A A' : k[X]) : ‖fr u (G ^ n * A + F ^ n * A') (G ^ n) y - aeval (u y) A‖ = (‖aeval (u y) F‖ / ‖aeval (u y) G‖) ^ n * ‖aeval (u y) A'‖ := by
    simp [fr, add_div, g]; ring
  have := H y ⟨m, l⟩ _ _ ((e A A').trans_lt (a y ⟨m, l⟩)) ((e Q Q').trans_lt (b y ⟨m, l⟩))
  rw [div_div_div_cancel_right₀ (by simp [g])] at this
  exact ⟨(div_ne_zero_iff.1 this.1).1, this.2⟩

variable [IsUltrametricDist k] [CompleteSpace k]

theorem glue_ann (r0 : 0 < r) (cV : IsCompact V) {F A' Q' : k[X]} (F1 : 0 < F.natDegree) (μ : k[X] → ℝ)
    (low : ∀ P : k[X], P.degree < F.degree → ∀ y ∈ V, ‖aeval (u y) P‖ = μ P) {a b : ℝ} (a0 : 0 < a) (ab : a < b)
    (full : ∀ c d, a ≤ c → c < d → d ≤ b → ∃ y ∈ V, c ≤ ‖aeval (u y) F‖ ∧ ‖aeval (u y) F‖ ≤ d)
    (h : ∀ y ∈ V, ‖aeval (u y) F‖ ≤ b → Good u s r A Q y) (h' : ∀ y ∈ V, a ≤ ‖aeval (u y) F‖ → Good u s r A' Q' y) :
    ∃ A Q : k[X], ∀ y ∈ V, Good u s r A Q y := by
  have F0 := ne_zero_of_natDegree_gt F1
  have Q0 : Q * Q' ≠ 0 := let ⟨y, m, v, w⟩ := full a b le_rfl ab le_rfl; mul_ne_zero (ne_zero_of_map (h y m w).1) (ne_zero_of_map (h' y m v).1)
  obtain ⟨c, d, ac, cd, db, gap⟩ := exists_gap (((Q * Q').rootSet_finite (AlgebraicClosure k)).image fun z => spectralNorm k _ (aeval z F)).eventually_cofinite_notMem ab
  have c0 := a0.trans ac
  have sp (A) {P} (v : P ∣ Q * Q') := split_at u F0 (AlgebraicClosure k) (c0.trans cd) A (ne_zero_of_dvd_ne_zero Q0 v)
    (fun z e l l' => gap _ l l' ⟨z, mem_rootSet.2 ⟨Q0, aeval_eq_zero_of_dvd_aeval_eq_zero v e⟩, rfl⟩) fun z _ => map_inv₀ (spectralMulAlgNorm k (AlgebraicClosure k)) z
  obtain ⟨A₁, Q₁, A₂, Q₂, i, o, dg, e1, e2⟩ := sp A (dvd_mul_right _ _)
  obtain ⟨A₃, Q₃, A₄, Q₄, i', o', dg', e3, e4⟩ := sp A' (dvd_mul_left _ _)
  have cI := cV.inter_right (isClosed_le (continuous_const (y := c)) (cont F))
  have cO := cV.inter_right (isClosed_le (cont F) (continuous_const (y := d)))
  obtain ⟨g₁, l₁, H₁⟩ := (i F1).1.approx cont cI r0 F0 c0 dg fun _ m => m.2
  obtain ⟨g₃, l₃, H₃⟩ := (i' F1).1.approx cont cI r0 F0 c0 dg' fun _ m => m.2
  obtain ⟨g₂, l₂, H₂⟩ := o.approx cont cO r0 F1 A₂ fun _ m => m.2
  obtain ⟨g₄, l₄, H₄⟩ := o'.approx cont cO r0 F1 A₄ fun _ m => m.2
  have G (A Q A' Q' : k[X]) (y) : Good u s r (A * Q' + Q * A') (Q * Q') y ↔ (aeval (u y) Q ≠ 0 ∧ aeval (u y) Q' ≠ 0) ∧ ‖fr u A Q y + fr u A' Q' y - s y‖ < r := by
    rw [Good, map_mul, mul_ne_zero_iff]; exact and_congr_right fun n => by simp [fr, div_add_div _ _ n.1 n.2]
  simp only [e1, e2, e3, e4, G] at h h'
  obtain ⟨L, L1, L2, L3⟩ := l₁.sub l₃
  obtain ⟨M, M1, M2, M3⟩ := l₂.sub l₄
  obtain ⟨c', d', cc, cd', dd, gen⟩ := exists_gap (generic (L + M).support Int.cast_injective fun i => μ ((L + M) i)) cd
  obtain ⟨x, mx, x1, x2⟩ := full c' d' (ac.trans cc).le cd' (dd.trans db).le
  have x0 := (c0.trans cc).trans_le x1
  have lw (i) := low ((L + M) i) ((degree_add_le _ _).trans_lt (max_lt (L1 i) (M1 i)))
  replace gen := gen _ x1 x2 x0 _ (fun i => aeval (u x) ((L + M) i) * aeval (u x) F ^ i) fun i _ => by rw [norm_mul, lw i x mx]; simp
  replace x1 := cc.le.trans x1
  replace x2 := x2.trans dd.le
  have T (i) (n : (L + M) i ≠ 0) (y) (m : y ∈ V) (l : ‖aeval (u y) F‖ ^ i ≤ ‖aeval (u x) F‖ ^ i) : ‖aeval (u y) ((L + M) i) * aeval (u y) F ^ i‖ < r := by
    grw [norm_mul, norm_zpow, l, lw i y m, ← lw i x mx, ← norm_zpow, ← norm_mul, gen i (Finsupp.mem_support_iff.2 n)]
    change ‖(L + M).sum fun i a => aeval (u x) a * aeval (u x) F ^ i‖ < r
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), ← L3, ← M3]
    exact (congrArg norm (by simp only [Pi.sub_apply]; abel)).trans_lt (usub (usub (h x mx (x2.trans db.le)).2 (ult (H₁ x ⟨mx, x1⟩).2 (H₂ x ⟨mx, x2⟩).2))
      (usub (h' x mx (ac.le.trans x1)).2 (ult (H₃ x ⟨mx, x1⟩).2 (H₄ x ⟨mx, x2⟩).2)))
  refine ⟨_, _, fun y m => (G A₁ Q₁ A₄ Q₄ y).2 ?_⟩
  rcases le_total ‖aeval (u y) F‖ ‖aeval (u x) F‖ with l | l
  · have v := l.trans x2
    have g := h y m (v.trans db.le)
    have : ‖(g₂ - g₄) y‖ < r := M3 y ▸ ultrametric_norm_sum_lt₅ r0 fun i n => by
      rw [Finsupp.mem_support_iff] at n
      have i0 : 0 ≤ i := not_not.1 (mt (M2 i) n)
      have e : (L + M) i = M i := by simp [L2 i i0.not_gt]
      simpa only [e] using T i (e ▸ n) y m (zpow_le_zpow_left₀ i0 (norm_nonneg _) l)
    exact ⟨⟨g.1.1, (H₄ y ⟨m, v⟩).1⟩, (congrArg norm (by simp only [Pi.sub_apply]; abel)).trans_lt (usub (ult g.2 (H₄ y ⟨m, v⟩).2) (ult this (H₂ y ⟨m, v⟩).2))⟩
  · have v := x1.trans l
    have g := h' y m (ac.le.trans v)
    have : ‖(g₁ - g₃) y‖ < r := L3 y ▸ ultrametric_norm_sum_lt₅ r0 fun i n => by
      rw [Finsupp.mem_support_iff] at n
      have i0 : i < 0 := not_not.1 (mt (L2 i) n)
      have e : (L + M) i = L i := by simp [M2 i i0.not_ge]
      simpa only [e] using T i (e ▸ n) y m (by simpa using Real.rpow_le_rpow_of_nonpos x0 l (Int.cast_nonpos.2 i0.le))
    exact ⟨⟨(H₁ y ⟨m, v⟩).1, g.1.2⟩, (congrArg norm (by simp only [Pi.sub_apply]; abel)).trans_lt (ult (usub g.2 (H₃ y ⟨m, v⟩).2) (ult this (H₁ y ⟨m, v⟩).2))⟩

theorem glue [CompactSpace Y] (dense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ c : k, a < ‖c‖ ∧ ‖c‖ < b) (r0 : 0 < r)
    (loc : ∀ y, ∃ A Q : k[X], ∀ z, (∀ P : k[X], ‖aeval (u z) P‖ = ‖aeval (u y) P‖) → ∀ᶠ w in 𝓝 z, Good u s r A Q w) :
    ∃ A Q : k[X], ∀ y, Good u s r A Q y := by
  have op (A Q : k[X]) : IsOpen {y | Good u s r A Q y} := isOpen_iff_eventually.2 fun y g => by
    obtain ⟨_, _, h⟩ := loc y
    replace h := h y fun _ => rfl
    exact h.mp (Good.ev cont g h.self_of_nhds)
  by_contra! n
  obtain ⟨V, -, ⟨cl, bad⟩, min⟩ := zorn_superset_nonempty {V : Set Y | IsClosed V ∧ ¬ ∃ A Q : k[X], ∀ y ∈ V, Good u s r A Q y} (fun S h ch ne => by
    refine ⟨⋂₀ S, ⟨isClosed_sInter fun _ m => (h m).1, fun ⟨A, Q, g⟩ => ?_⟩, fun _ => Set.sInter_subset_of_mem⟩
    have := ne.to_subtype
    obtain ⟨V, e⟩ := exists_subset_nhds_of_isCompact' (V := fun V : S => V.1) (fun a b => (ch.total a.2 b.2).elim (⟨a, le_rfl, ·⟩) (⟨b, ·, le_rfl⟩))
      (fun V => (h V.2).1.isCompact) (fun V => (h V.2).1) (mem_nhdsSet_iff_forall.2 fun y m => (op A Q).mem_nhds (g y (by simpa using m)))
    exact (h V.2).2 ⟨A, Q, e⟩) .univ ⟨isClosed_univ, by simpa using n⟩
  have sub {T : Set Y} (c : IsClosed T) {y} (m : y ∈ V) (n : y ∉ T) : ∃ A Q : k[X], ∀ y ∈ V ∩ T, Good u s r A Q y :=
    not_not.1 fun b => n (min ⟨cl.inter c, b⟩ Set.inter_subset_left m).2
  suffices H : ∀ F : k[X], ∀ y ∈ V, ∀ z ∈ V, ‖aeval (u z) F‖ ≤ ‖aeval (u y) F‖ by
    rcases V.eq_empty_or_nonempty with rfl | ⟨y, m⟩
    · simp at bad
    obtain ⟨A, Q, h⟩ := loc y
    exact bad ⟨A, Q, fun z n => (h z fun P => (H P y m z n).antisymm (H P z n y m)).self_of_nhds⟩
  intro F
  induction F using (degree_lt_wf (R := k)).induction with | _ F ih
  refine fun y my z mz => not_lt.1 fun l => bad ?_
  obtain ⟨a, b, ya, ab, bz, -⟩ := exists_gap (eventually_true _) l
  have a0 := (norm_nonneg _).trans_lt ya
  obtain ⟨A, Q, h⟩ := sub (isClosed_le (cont F) continuous_const) mz bz.not_ge
  obtain ⟨A', Q', h'⟩ := sub (isClosed_le continuous_const (cont F)) my ya.not_ge
  by_cases! g : ∃ c : k, a ≤ ‖c‖ ∧ ‖c‖ ≤ b ∧ ∀ y ∈ V, ‖aeval (u y) F‖ ≠ ‖aeval (u y) (C c)‖
  · obtain ⟨c, ac, cb, ne⟩ := g
    obtain ⟨n, v, w⟩ := ((glue_apart cont r0 cl.isCompact (A' := A') (Q' := Q') ne fun y m l => h y ⟨m, l.trans (by simpa)⟩).and
      (glue_apart cont r0 cl.isCompact (A' := A) (Q' := Q) (fun y m => (ne y m).symm) fun y m l => h' y ⟨m, le_trans (by simpa) l⟩)).exists
    exact ⟨_, _, fun y m => (le_total _ _).elim (v y m) fun l => by simpa only [add_comm] using w y m l⟩
  refine glue_ann cont r0 cl.isCompact (F := F) (Nat.pos_of_ne_zero fun e => ?_) (fun P => ‖aeval (u y) P‖)
    (fun P d z m => (ih P d y my z m).antisymm (ih P d z m y my)) a0 ab (fun c d ac cd db => ?_) (fun y m l => h y ⟨m, l⟩) fun y m l => h' y ⟨m, l⟩
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 e; simp at l
  obtain ⟨e, e1, e2⟩ := dense c d (a0.le.trans ac) cd
  obtain ⟨y, m, h⟩ := g e (ac.trans e1.le) (e2.le.trans db)
  exact ⟨y, m, by simp [h, e1.le, e2.le]⟩
end

variable (k) in
structure Tower (u : ℕ → ∀ y, Ω y) : Prop where
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ c : k, a < ‖c‖ ∧ ‖c‖ < b
  cont : ∀ n (P : k[X]), Continuous fun y => ‖aeval (u n y) P‖
  up : ∀ n (P : k[X]), ∀ᶠ m in atTop, ∃ Q : k[X], ∀ y, aeval (u m y) Q = aeval (u n y) P
  sep : ∀ y z, (∀ n (P : k[X]), ‖aeval (u n z) P‖ = ‖aeval (u n y) P‖) → y = z

namespace Tower
variable {u : ℕ → ∀ y, Ω y} (h : Tower k u)
include h

theorem apart (c : IsCompact V) {y} (n : y ∉ V) : ∀ᶠ x in atTop ×ˢ 𝓝 y, ∀ z ∈ V, ¬ ∀ P : k[X], ‖aeval (u x.1 z) P‖ = ‖aeval (u x.1 x.2) P‖ :=
  ev_all c fun z m => by
    have := mt (h.sep y z) fun e => n (e ▸ m)
    simp only [not_forall] at this
    obtain ⟨j, P, e⟩ := this
    obtain ⟨U, U', a, b, d⟩ := t2_separation_nhds e
    filter_upwards [((h.up j P).prod_mk ((h.cont j P).continuousAt.eventually_mem b)).prod_mk ((h.cont j P).continuousAt.eventually_mem a)] with x ⟨⟨⟨Q, e⟩, b⟩, a⟩ H
    exact d.ne_of_mem a b (by simpa only [e] using H Q)

variable [IsUltrametricDist k] [CompleteSpace k]

theorem glue (r0 : 0 < r) (c : IsCompact V) (loc : ∀ y ∈ V, ∃ (n : ℕ) (A Q : k[X]), ∀ᶠ z in 𝓝 y, Good (u n) s r A Q z) :
    ∃ (n : ℕ) (A Q : k[X]), ∀ y ∈ V, Good (u n) s r A Q y := by
  have := isCompact_iff_compactSpace.1 c
  have t : Tower k fun n (y : V) => u n y := ⟨h.dense, fun n P => (h.cont n P).comp continuous_subtype_val,
    fun n P => (h.up n P).mono fun _ => Exists.imp fun _ e y => e y, fun y z e => Subtype.ext (h.sep _ _ e)⟩
  obtain ⟨n, H⟩ := (ev_all (l := atTop) isCompact_univ (P := fun n (y : V) => ∃ A Q : k[X], ∀ z : V,
      (∀ P : k[X], ‖aeval (u n z) P‖ = ‖aeval (u n y) P‖) → ∀ᶠ w : V in 𝓝 z, Good (u n) s r A Q w) fun y _ => by
    obtain ⟨n, A, Q, g⟩ := loc y y.2
    filter_upwards [t.apart (isOpen_setOf_eventually_nhds (p := fun z : V => Good (u n) s r A Q z)).isClosed_compl.isCompact (y := y)
      (not_not.2 (continuousAt_subtype_val.eventually g)), ((h.up n A).and (h.up n Q)).prod_inl _] with x H ⟨⟨A', a⟩, Q', q⟩
    exact ⟨A', Q', fun z e => by simp only [Good, fr, a, q]; exact not_not.1 (H z · e)⟩).exists
  obtain ⟨A, Q, g⟩ := PerfectoidKunneth.glue (s := fun y : V => s y) (t.cont n) h.dense r0 fun y => H y trivial
  exact ⟨n, A, Q, fun y m => g ⟨y, m⟩⟩

theorem split {V'} (c : IsCompact V) (c' : IsCompact V') {n} (g : ∀ y ∈ V ∩ V', Good (u n) s r A Q y) :
    ∃ (n : ℕ) (A Q A' Q' : k[X]), (∀ y ∈ V, aeval (u n y) Q ≠ 0) ∧ (∀ y ∈ V', aeval (u n y) Q' ≠ 0) ∧
      ∀ y ∈ V ∩ V', ‖fr (u n) A Q y + fr (u n) A' Q' y - s y‖ < r := by
  obtain ⟨m, H, ⟨A', a⟩, Q', q⟩ := ((ev_all (P := fun m y => ∀ z ∈ V', ¬ ∀ P : k[X], ‖aeval (u m z) P‖ = ‖aeval (u m y) P‖)
    (c.inter_right (isClosed_eq (h.cont n Q) (continuous_const (y := 0))))
    fun y m => h.apart c' fun m' => (g y ⟨m.1, m'⟩).1 (norm_eq_zero.1 m.2)).and ((h.up n A).and (h.up n Q))).exists
  simp only [Good, fr, ← a, ← q] at g H
  by_cases Q0 : Q' = 0
  · exact ⟨0, 0, 1, 0, 1, by simp, by simp, fun y m => by simpa [Q0] using g y m⟩
  obtain ⟨A₁, Q₁, A₂, Q₂, v, w, -, rfl, rfl⟩ := PerfectoidKunneth.split (S := fun P => ∀ y ∈ V, aeval (u m y) P ≠ 0) (T := fun P => ∀ y ∈ V', aeval (u m y) P ≠ 0)
    (fun Q i => ⟨fun _ _ => (i.map _).ne_zero, fun _ _ => (i.map _).ne_zero⟩) (by simp +contextual) (by simp +contextual) A' Q0 fun P i d => by
      by_contra! ⟨⟨y, my, hy⟩, z, mz, hz⟩
      refine H y ⟨my, norm_eq_zero.2 (aeval_eq_zero_of_dvd_aeval_eq_zero d hy)⟩ z mz fun F => ?_
      have I := integral_aeval i.ne_zero hz F
      rw [norm_eq_spectral I, norm_eq_spectral (integral_aeval i.ne_zero hy F)]
      refine congrArg spectralValue (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible I) ?_ (minpoly.monic I))
      rw [← aeval_comp, i.dvd_iff_aeval_eq_zero hy, ← i.dvd_iff_aeval_eq_zero hz, aeval_comp, minpoly.aeval]
  exact ⟨m, A₁, Q₁, A₂, Q₂, v, w, fun y m => by simpa [fr, div_add_div _ _ (v y m.1) (w y m.2)] using (g y m).2⟩

end Tower
end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
