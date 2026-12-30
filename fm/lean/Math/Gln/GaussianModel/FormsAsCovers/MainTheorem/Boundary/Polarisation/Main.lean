import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Volumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FixedThickness

namespace FormsAsCovers.Summit.Model
open Grand Grand.Limit Filter Topology Finset
open Transport (Polar ArePolar)
open scoped Pointwise

variable {P I : Type} [Divisors P] {d r k g : ℕ} {X : Model P d} {A U a b f u v : P → ℝ} {s : Fin r → P → ℝ} {c δ N w : ℝ}

theorem mem_deg_of_dominates {H : (convex P).Convex} (m : A ∈ Deg H) (k : Dominates A u) : u ∈ Deg H := m.imp fun _ h =>
  ⟨(k.mono h.2).1, (k.mono h.2).2⟩

variable (X f s) in
structure IsGrid : Prop where
  inscribes : X.NearlyContainsPolytopes
  fibre : ∃ u, X.InChart u ∧ u ⊔ 0 = f
  segment (j) : X.IsSegment (s j)
  spans : X.Spans (r + 1) (f + ∑ j, s j)
  theta : X.HasTheta (f + ∑ j, s j)

variable (X f s k N g A) in
structure IsBox : Prop where
  shape : X.IsShape k k A
  fast : N ≤ g
  sides : ∃ t : Fin r → ℝ, (∀ j, N ≤ t j) ∧ ∑ j, t j • s j ≤ A ∧ X.Effective (majorant + (k : ℝ) • ((g : ℝ) • f + ∑ j, t j • s j) - A)

variable (X U A w f) in
structure IsAbout (h : P → ℝ) : Prop where
  nonneg : 0 ≤ h
  convex : IsConvex ((2 : ℝ) • (h - U) + f - A)
  le : X.Effective (U + A - h + (w • h + f))
  ge : X.Effective (h - (U + A) + (w • h + f))

theorem IsAbout.of_add (z : 0 ≤ U + A) (w0 : 0 ≤ w) (f0 : 0 ≤ f) (cv : IsConvex (A + f)) (c : IsConvex v) (p : 0 ≤ v) (k : X.Effective (w • (U + A + v) + f - v)) :
    X.IsAbout A U f w (U + A + v) :=
  ⟨add_nonneg z p, Set.mem_of_eq_of_mem (by module) (Divisors.add_mem cv (Divisors.smul_mem zero_le_two c)), k.mono (le_of_eq (by abel)),
    .of_nonneg (add_nonneg (by simpa) (add_nonneg (smul_nonneg w0 (add_nonneg z p)) f0))⟩

theorem IsAbout.refl (z : 0 ≤ U + A) (w0 : 0 ≤ w) (f0 : 0 ≤ f) (cv : IsConvex (A + f)) : X.IsAbout A U f w (U + A) := by
  simpa using of_add (X := X) (v := 0) z w0 f0 cv .zero le_rfl (.of_nonneg (by simpa using add_nonneg (smul_nonneg w0 z) f0))

namespace IsGrid
variable (G : X.IsGrid f s)
include G

theorem first : X.IsSegment f := let ⟨_, m, e⟩ := G.fibre; e ▸ isSegment_pos m.mem

theorem nonneg : 0 ≤ f + ∑ j, s j := add_nonneg G.first.1 (sum_nonneg fun j _ => (G.segment j).1)

theorem convex_box {t : Fin r → ℝ} (p : 0 ≤ c) (q : ∀ j, 0 ≤ t j) : IsConvex (c • f + ∑ j, t j • s j) :=
  convex_add (G.first.smul p).convex ((convex P).Convex.sum_mem fun j _ => ((G.segment j).smul (q j)).convex)

theorem line : X.line.IsGrid (f ∘ Prod.fst) (Matrix.vecCons Near.Line.pt (s · ∘ Prod.fst)) := by
  have e : f ∘ Prod.fst + ∑ j, Matrix.vecCons Near.Line.pt (s · ∘ Prod.fst) j = (f + ∑ j, s j) ∘ Prod.fst + Near.Line.pt := by ext; simp [Fin.sum_univ_succ]; ring
  have pt : X.line.IsSegment Near.Line.pt := isSegment_pos inChart_snd.mem
  have z : (0 : P × ℝ → ℝ) ≤ _ ∘ Prod.fst := fun _ => G.nonneg _
  obtain ⟨u, m, k⟩ := G.fibre
  exact ⟨G.inscribes.line, ⟨_, m.pull X.toLine, k ▸ rfl⟩, Fin.cons pt fun j => (G.segment j).pull X.toLine,
    e ▸ G.spans.line (by simpa using G.convex_box zero_le_one fun _ => zero_le_one),
    e ▸ (G.theta.line G.nonneg).trans (.of_le (c := 1) (add_nonneg z pt.1) (.of_nonneg (by simpa using pt.1))) z (add_nonneg z pt.1)⟩

theorem mono {t : Fin r → P → ℝ} (seg : ∀ j, X.IsSegment (t j)) (l : s ≤ t) : X.IsGrid f t := by
  have le : f + ∑ j, s j ≤ f + ∑ j, t j := add_le_add_right (sum_le_sum fun j _ => l j) _
  have cv {t : Fin r → P → ℝ} (h : ∀ j, X.IsSegment (t j)) := convex_add G.first.convex ((convex P).Convex.sum_mem (t := univ) fun j _ => (h j).convex)
  obtain ⟨U, u, c, pos, k⟩ := G.spans
  exact ⟨G.inscribes, G.fibre, seg, ⟨U, u, c, pos, fun N => (k N).trans (Free.vol_mono X (convex_add u (convex_natCast N (cv G.segment)))
    (convex_add u (convex_natCast N (cv seg))) (by grw [le]))⟩, G.theta.trans (.of_le (c := 1) (G.nonneg.trans le) (.of_nonneg (by rwa [one_smul, sub_nonneg]))) G.nonneg (G.nonneg.trans le)⟩

theorem line_abs : X.line.IsGrid (f ∘ Prod.fst) (Matrix.vecCons |Prod.snd| (s · ∘ Prod.fst)) :=
  G.line.mono (Fin.cons (isSegment_abs inChart_snd.mem) fun j => G.line.segment j.succ) (Fin.cons (fun _ => max_le (le_abs_self _) (abs_nonneg _)) fun _ => le_rfl)

theorem eventually_wide (big : X.IsBig A) (u : IsConvex U) (k : ℕ) : ∀ᶠ M : ℕ in atTop, ∀ g ≥ (1 : ℝ), ∀ t : Fin r → ℝ, (∀ j, 1 ≤ t j) →
    2 * X.vol (U + (k : ℝ) • (g • f + ∑ j, t j • s j)) ≤ X.vol (A + ((M * g) • f + ∑ j, t j • s j)) := by
  have all : ∀ j, X.IsSegment (Matrix.vecCons f s j) := Fin.cons G.first G.segment
  obtain ⟨c, pos, low⟩ := Spans.box (by simpa [Fin.sum_univ_succ] using G.spans) all big
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop
    (4 * 2 ^ r * X.vol (U + ∑ j, (k : ℝ) • Matrix.vecCons f s j))] with M z late g one t ones
  have p j := one_pos.trans_le (ones j)
  have x := low (Matrix.vecCons (M * g) t) (Fin.cons (show 0 < M * g by positivity) p)
  have y := vol_box_le (fun j => (all j).smul k.cast_nonneg) (t := Matrix.vecCons g t) (Fin.cons one ones) univ u
  simp only [smul_comm _ (k : ℝ), ← smul_sum] at y late
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at x y late
  rw [prod_mul_distrib, Fin.prod_const] at y
  linarith [mul_le_mul_of_nonneg_right late (mul_pos (one_pos.trans_le one) (prod_pos (s := univ) fun j _ => p j)).le]

variable (big : X.IsBig U) (maj : majorant ∈ Deg ⟨U, big.convex⟩)
include maj

set_option maxHeartbeats 800000 in
theorem exists_polar_under (pos : 0 < δ) (k : ℕ) : ∃ n e, ∀ᶠ M : ℕ in atTop, ∀ w > 0, ∃ Z, 0 ≤ Z ∧ Dominates (δ • U) Z ∧ ∃ N, ∀ ⦃H⦄ ⦃h F : Deg H⦄ ⦃g A A'⦄,
    X.IsBox k g A f s N → IsConvex A' → A ≤ A' → X.Effective ((w / 2) • h.1 - (A' - A)) →
    X.IsAbout A' U ((g : ℝ) • f) w h → F.1 = (M * g : ℝ) • f → ∃ m : Z ∈ Deg H, Nonempty (Polar X n e w h F ⟨Z, m⟩) := by
  classical
  obtain ⟨C, C0, D, hD, den⟩ := G.theta.exists G.nonneg
  have narrow {x : ℝ} (p : 0 < x) (y : ℝ) (q : 0 ≤ y) : ∀ᶠ ε in 𝓝[>] 0, IsConvex (x • U - (ε * y) • majorant) := by
    obtain ⟨c, -, dom⟩ := maj
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun ε => ε * y * c) (by fun_prop) 0 0 (by simp)).eventually_le_const p)] with ε z l
    exact Set.mem_of_eq_of_mem (by module) (Divisors.add_mem (Divisors.smul_mem (mul_nonneg (le_of_lt z) q) dom) (Divisors.smul_mem (sub_nonneg.2 l) big.convex))
  obtain ⟨ε, (ε0 : 0 < ε), thin, slight⟩ := (eventually_mem_nhdsWithin.and ((narrow pos (C + 4) (by positivity)).and (narrow one_pos 3 (by simp)))).exists
  obtain ⟨n₀, Q, q, Q0, near⟩ : ∃ n Q, IsPolytope Q ∧ 0 ≤ Q ∧ ∀ p, Q (X.val n p) ≤ U p + ε * majorant p ∧ U p ≤ Q (X.val n p) + ε * X.weak p := by
    obtain ⟨n, Q, q, l⟩ := G.inscribes big.convex ε ε0
    exact ⟨n, _, q.sup .zero, le_sup_right, fun p => ⟨sup_le (sub_le_iff_le_add.1 (l p).1) (add_nonneg (big.nonneg p) (mul_pos ε0 (majorant_pos p)).le),
      (l p).2.trans (add_le_add_left le_sup_left _)⟩⟩
  obtain ⟨e, shape⟩ : ∃ e, X.IsShape n₀ e (Q ∘ X.val n₀) := let ⟨s, ne, e⟩ := q
    ⟨_, fun η z => ⟨s, ne, le_rfl, fun p => by simpa [e] using (mul_pos z (majorant_pos p)).le⟩⟩
  obtain ⟨u, chart, fib⟩ := G.fibre
  obtain ⟨n, ⟨φ, rfl⟩, l₀, lk⟩ := (chart.eventually.and ((eventually_ge_atTop n₀).and (eventually_ge_atTop k))).exists
  obtain ⟨τ, τ0, tiny⟩ : ∃ τ : ℚ, (0 : ℝ) < τ ∧ ∀ p, τ * (X.chart n).H (X.val n p) ≤ ε * majorant p := by
    obtain ⟨M, l⟩ := Divisors.exists_le (isBig_chart (X := X) n).convex
    obtain ⟨τ, z, lt⟩ := exists_rat_btwn (show 0 < ε / (|M| + 1) by positivity)
    refine ⟨τ, z, fun p => (mul_le_mul_of_nonneg_left (le_of_abs_le (l p)) z.le).trans ?_⟩
    rw [← mul_assoc]; rw [lt_div_iff₀ (by positivity)] at lt
    exact mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self M]) (majorant_pos p).le
  obtain ⟨T, neT, eT⟩ := (X.chart n).polytope.ratCast_smul (q := τ) (mod_cast τ0.le)
  have half := (isBig_chart (X := X) n).smul (half_pos τ0)
  obtain ⟨η, round, η0, ηε⟩ := ((half.eventually_smul isConvex_majorant).and (Ioo_mem_nhdsGT ε0)).exists
  have cU := convex_add big.convex (Divisors.smul_mem (show 0 ≤ ε * 3 by positivity) Divisors.majorant_mem)
  refine ⟨n, (e * k + 1) * #T, ?_⟩
  filter_upwards [G.eventually_wide half (convex_add cU Divisors.majorant_mem) k, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with M wide M1 w w0
  obtain ⟨θ, θ0, θw, θ1⟩ : ∃ θ > 0, θ ≤ w / 2 ∧ θ ≤ 1 := ⟨_, lt_min (half_pos w0) one_pos, min_le_left .., min_le_right ..⟩
  obtain ⟨j, den⟩ := (den (u := U - Q ∘ X.val n₀) (v := 0) ε0 θ0 (big.convex.isDivisor.sub shape.convex.isDivisor) IsConvex.zero.isDivisor le_rfl (.zero G.nonneg)
    (fun p => by dsimp; linarith [near p]) big).exists
  obtain ⟨N, den, N1⟩ := (den.and (eventually_ge_atTop 1)).exists
  have Z0 : 0 ≤ ε • (D j + (4 : ℝ) • majorant) := smul_nonneg ε0.le (add_nonneg (hD j).1 fun p => (mul_pos four_pos (majorant_pos p)).le)
  have dom : Dominates (δ • U) (ε • (D j + (4 : ℝ) • majorant)) :=
    ⟨(((big.convex.const_mul pos.le).add (isConvex_majorant.const_mul (c := ε * (C + 4)) (by positivity))).add (.of_unit (Submodule.smul_mem _ ε (hD j).2))).congr
      fun _ => by dsimp; ring, (thin.add (.of_unit (Submodule.smul_mem _ (-ε) (hD j).2))).congr fun _ => by dsimp; ring⟩
  refine ⟨_, Z0, dom, 2 * N, fun H h F g A A' ⟨shapeA, fast, t, long, lo, hi⟩ cA' under gap about eF => ?_⟩
  have t1 j : 1 ≤ t j := by linarith [long j]
  have t0 j := zero_le_one.trans (t1 j)
  have A0 := (sum_nonneg fun j _ => smul_nonneg (t0 j) (G.segment j).1).trans lo
  have f0 p : 0 ≤ g * f p := mul_nonneg g.cast_nonneg (G.first.1 p)
  have more : (g : ℝ) • f ≤ F := fun p => by simpa [eF, mul_assoc] using le_mul_of_one_le_left (f0 p) M1
  have cF : IsConvex F.1 := eF ▸ (G.first.smul (by positivity)).convex
  have c₀ := convex_add cU cA'
  have rest := about.convex.add (G.first.smul (mul_nonneg (sub_nonneg.2 M1) g.cast_nonneg)).convex
  have below {u v : P → ℝ} (a : IsConvex u) (b : IsConvex v) (e : ∀ p, u p + v p = 2 * U p + A' p) : Dominates (2 • h + F).1 u :=
    ⟨(((rest.add b).add a).add a).congr fun p => by simp [eF]; linarith [e p], (rest.add b).congr fun p => by simp [eF]; linarith [e p]⟩
  have dom₀ := below c₀ slight fun _ => by dsimp; ring
  obtain ⟨S, neS, few, close⟩ := (shape.mono l₀ le_rfl).add (shapeA.mono lk le_rfl) η η0
  have eq (V : Val (X.E n)) : (insert 0 S + T).sup' (.add (by simp) neT) V = max 0 (S.sup' neS V) + τ * (X.chart n).H V :=
    (sup'_image₂_left ..).trans (by simp only [map_add, ← add_sup', ← sup'_add]; rw [sup'_insert neS, map_zero, ← congrFun eT V]; rfl)
  obtain ⟨R, eR⟩ : ∃ R : P → ℝ, ∀ p, R p = (insert 0 S + T).sup' (.add (by simp) neT) (X.val n p) := ⟨_, fun _ => rfl⟩
  have cR : IsConvex R := (X.isConvex ⟨insert 0 S + T, .add (by simp) neT, rfl⟩).congr fun p => (eR p).symm
  have range p : R p ≤ U p + ε * 3 * majorant p + A p ∧ Q (X.val n₀ p) + A p - η * majorant p + τ * (X.chart n).H (X.val n p) ≤ R p := by
    have x := abs_le.1 (close p); have y := big.nonneg p; have z := A0 p
    dsimp at x y z; rw [eR, eq]
    exact ⟨by rw [← le_sub_iff_add_le]; apply max_le <;> linarith [tiny p, near p, mul_pos ε0 (majorant_pos p), mul_lt_mul_of_pos_right ηε (majorant_pos p)],
      by linarith [le_max_right 0 (S.sup' neS (X.val n p))]⟩
  refine ⟨mem_deg_of_dominates (Submodule.smul_mem _ δ (mem_deg_of_dominates (Subtype.prop _) (below big.convex (big.convex.add cA') fun _ => by ring))) dom, ⟨{
    φ := (M * g) • φ
    fibre p := by simp [eF, ← fib, mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ M * g by positivity), max_comm]
    vertices := insert 0 S + T
    nonempty := _
    few := card_add_le.trans (by grw [card_insert_le, few])
    big := ⟨τ, τ0, fun V => (le_add_of_nonneg_left (le_max_left ..)).trans (eq V).ge⟩
    Q := R
    polytope := eR
    wide := ?_
    h₀ := ⟨_, mem_deg_of_dominates (Subtype.prop _) dom₀⟩
    convex := c₀
    dom := ⟨dom₀.1, dom₀.2⟩
    le p := (range p).1.trans (add_le_add le_rfl (under p))
    error := (U - Q ∘ X.val n₀ - ε • D j)⁺ + (A' - A)
    nonneg := ⟨about.nonneg, Z0, add_nonneg (posPart_nonneg _) (sub_nonneg.2 under), w0.le⟩
    ge p := ?_
    denominator := ((den.add (.of_convex (Divisors.smul_mem (half_pos θ0).le about.convex))).add gap).mono fun p => ?_
    h₁ := U + A'
    near := by constructor <;> intro p <;> have := (hD j).1 p <;> dsimp at this ⊢ <;> linarith [mul_pos ε0 (majorant_pos p), mul_nonneg ε0.le this]
    compare := ⟨about.le.mono (by grw [more]), about.ge.mono (by grw [more])⟩ }⟩⟩
  · refine (mul_le_mul_of_nonneg_left ((hi.mono fun p => ?_).vol_le cR (convex_add (convex_add cU Divisors.majorant_mem)
      (convex_natCast k (G.convex_box g.cast_nonneg t0)))) zero_le_two).trans ((wide g (by linarith) t t1).trans
        ((round.mono fun p => ?_).vol_le (convex_add half.convex (G.convex_box (by positivity) t0)) (convex_add cR cF)))
    · dsimp; linarith [range p]
    · have x := lo p; have y := Q0 (X.val n₀ p); rw [eF]; dsimp at x y ⊢; linarith [range p]
  · have x := half.nonneg p; dsimp at x ⊢
    linarith [range p, le_posPart (U p - Q (X.val n₀ p) - ε * D j p), mul_lt_mul_of_pos_right ηε (majorant_pos p)]
  have x := ((smul_sum ..).trans_le (sum_le_sum fun j _ => smul_le_smul_of_nonneg_right (long j) (G.segment j).1)).trans (lo.trans under) p
  have y := more p
  dsimp at x y ⊢
  linarith [mul_le_mul_of_nonneg_left x θ0.le, mul_le_mul_of_nonneg_right θw (about.nonneg p), mul_le_of_le_one_left (f0 p) θ1,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fast (G.first.1 p)) θ0.le]

theorem exists_polar (pos : 0 < δ) (k : ℕ) : ∃ n e, ∀ᶠ M : ℕ in atTop, ∀ w > 0, ∃ Z, 0 ≤ Z ∧ Dominates (δ • U) Z ∧ ∃ N, ∀ ⦃H⦄ ⦃h F : Deg H⦄ ⦃g A⦄,
    X.IsBox k g A f s N → X.IsAbout A U ((g : ℝ) • f) w h → F.1 = (M * g : ℝ) • f → ∃ m : Z ∈ Deg H, Nonempty (Polar X n e w h F ⟨Z, m⟩) :=
  (G.exists_polar_under big maj pos k).imp fun _ => .imp fun _ k => k.mono fun _ k w p => (k w p).imp fun _ => .imp_right <| .imp_right <| .imp fun _ k _ _ _ _ _ box about =>
    k box box.shape.convex le_rfl (.of_nonneg (by simpa using smul_nonneg (half_pos p).le about.nonneg)) about

theorem exists_polar_box (pos : 0 < δ) : ∃ n e, ∀ᶠ M : ℕ in atTop, ∀ w > 0, ∃ Z, 0 ≤ Z ∧ Dominates (δ • U) Z ∧ ∃ N : ℝ, ∀ ⦃H⦄ ⦃h F : Deg H⦄ ⦃g : ℕ⦄ ⦃t : Fin r → ℝ⦄ ⦃v⦄,
    N ≤ g → (∀ j, N ≤ t j) → IsConvex v → 0 ≤ v → X.Effective (w • h.1 + (g : ℝ) • f - v) → h.1 = U + ((g : ℝ) • f + ∑ j, t j • s j) + v → F.1 = (M * g : ℝ) • f →
      ∃ m : Z ∈ Deg H, Nonempty (Polar X n e w h F ⟨Z, m⟩) := by
  obtain ⟨k, shape, one⟩ : ∃ k, (∀ x : ℕ × (Fin r → ℝ), X.IsShape k k ((x.1 : ℝ) • f + ∑ j, |x.2 j| • s j)) ∧ 1 ≤ k :=
    (((G.first.areShapes.smul fun _ => Nat.cast_nonneg _).add (.sum fun j => (G.segment j).areShapes.smul fun _ => abs_nonneg _)).eventually.and (eventually_ge_atTop 1)).exists
  obtain ⟨n, e, main⟩ := G.exists_polar big maj pos k
  refine ⟨n, e, main.mono fun M main w w0 => ?_⟩
  obtain ⟨Z, Z0, dom, N, main⟩ := main w w0
  refine ⟨Z, Z0, dom, |N|, fun H h F g t v fast long cv v0 eff eq => ?_⟩
  have t0 j := (abs_nonneg N).trans (long j)
  have fib := G.first.smul g.cast_nonneg
  have A0 := add_nonneg fib.1 (sum_nonneg (s := univ) fun j _ => ((G.segment j).smul (t0 j)).1)
  exact main ⟨by simpa only [abs_of_nonneg (t0 _)] using shape (g, t), le_of_abs_le fast, t, fun j => le_of_abs_le (long j), le_add_of_nonneg_left fib.1,
    .of_nonneg (sub_nonneg.2 (le_add_of_nonneg_of_le (fun p => (majorant_pos p).le) (le_smul_of_one_le_left A0 (Nat.one_le_cast.2 one))))⟩
    (eq ▸ .of_add (add_nonneg big.nonneg A0) w0.le fib.1 (convex_add (G.convex_box g.cast_nonneg t0) fib.convex) cv v0 (eq ▸ eff))

theorem arePolar {l : Filter I} {H : I → (convex P).Convex} {h F : ∀ i, Deg (H i)} {g : I → ℕ} {A : I → P → ℝ} (box : ∀ N, ∀ᶠ i in l, X.IsBox k (g i) (A i) f s N)
    (eq : ∀ᶠ i in l, (F i).1 = (g i : ℝ) • f ∧ IsConvex ((h i).1 - U)) (about : ∀ w > 0, ∃ M > (0 : ℕ), ∀ᶠ i in l, X.IsAbout (A i) U ((M * g i : ℝ) • f) w (h i)) :
    ArePolar X l h F := fun w pos => by
  obtain ⟨⟨n, e, main⟩, K, K0, about⟩ := And.intro (G.exists_polar big maj pos k) (about w pos)
  obtain ⟨M, main, M0⟩ := (main.and (eventually_gt_atTop 0)).exists
  obtain ⟨Z, -, dom, N, main⟩ := main w pos
  refine ⟨n, e, M * K, by positivity, ?_⟩
  filter_upwards [box N, eq, about] with i ⟨shape, fast, t, long, lo, hi⟩ ⟨eF, cv⟩ about
  have more : (g i : ℝ) ≤ (K * g i : ℕ) := mod_cast Nat.le_mul_of_pos_left _ K0
  obtain ⟨m, p⟩ := main (h := h i) (F := (M * K) • F i) ⟨shape, fast.trans more, t, long, lo, hi.mono (by have := G.first.1; gcongr _ + _ • (?_ • _ + _) - _)⟩
    (by simpa) (by rw [Submodule.coe_smul_of_tower, eF]; module)
  exact ⟨_, ⟨(dom.1.add (cv.const_mul pos.le)).congr fun _ => by dsimp; ring, (dom.2.add (cv.const_mul pos.le)).congr fun _ => by dsimp; ring⟩, p⟩

end IsGrid

theorem IsGrid.arePolar_slow (G : X.IsGrid f s) {H : (convex P).Convex} (big : X.IsBig H) (maj : majorant ∈ Deg H) {a b : Deg H} (shape : X.AreShapes fun _ : ℕ => a.1)
    (lo : ∑ j, s j ≤ a) (hi : a.1 ≤ c • ∑ j, s j) (e : b.1 = f) (q : ℕ) {g : ℕ → ℕ} (lim : Tendsto g atTop atTop) :
    ArePolar X (H := fun _ => H) atTop (fun N => (convex P).polar H + N • a + q • g N • b) (g · • b) := by
  obtain ⟨k, shape, lc, lq⟩ := (((shape.smul Nat.cast_nonneg).add (G.first.areShapes.smul (c := fun N => q * g N) fun _ => by positivity)).eventually.and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c).and (eventually_ge_atTop q))).exists
  have eq (N : ℕ) : ((convex P).polar H + N • a + q • g N • b).1 = H + ((N : ℝ) • a.1 + (q * g N : ℝ) • f) := by ext; simp [e, Tests.Space.polar]; ring
  have s0 : 0 ≤ ∑ j, s j := sum_nonneg fun j _ => (G.segment j).1
  refine G.arePolar big maj (k := k) (g := g) (A := fun N => (N : ℝ) • a.1 + (q * g N : ℝ) • f) (fun x => ?_)
    (.of_forall fun N => ⟨by ext; simp [e], by rw [eq, add_sub_cancel_left]; exact (shape N).convex⟩) fun w z => ⟨1, one_pos, .of_forall fun N => ?_⟩
  · have late := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
    filter_upwards [late, lim.eventually late] with N x y
    refine ⟨shape N, y, fun _ => N, fun _ => x, le_add_of_le_of_nonneg (by rw [← smul_sum]; gcongr) (G.first.smul (by positivity)).1,
      .of_nonneg (sub_nonneg.2 (le_add_of_nonneg_of_le (fun p => (majorant_pos p).le) ?_))⟩
    have := G.first.1
    rw [← smul_sum, smul_add, smul_smul (k : ℝ) _ f, smul_comm (k : ℝ), add_comm]
    gcongr; grw [hi, lc]
  have fib := G.first.smul (c := (1 : ℕ) * g N) (by positivity)
  exact eq N ▸ .refl (add_nonneg big.nonneg (add_nonneg (smul_nonneg N.cast_nonneg (s0.trans lo)) (G.first.smul (by positivity)).1)) z.le fib.1 ((shape N).convex.add fib.convex)

namespace IsGrid
variable (G : X.IsGrid f ![a])
include G

theorem spans_two : X.Spans 2 (f + a) := by simpa using G.spans

theorem not_negligible : ¬X.Negligible f a := G.spans_two.not_negligible G.first (G.segment 0)

theorem covers (hb : X.IsSegment b) (base : X.Negligible (f + a) b) : X.Covers (f + a) b :=
  G.spans_two.covers (G.first.convex.add (G.segment 0).convex) hb.convex X.isBig_first (G.spans_two.exists_le G.first (G.segment 0) hb base).choose_spec

theorem exchange (hb : X.IsSegment b) (base : X.Negligible (f + a) b) (free : ¬X.Negligible f b) : X.IsGrid f ![b] ∧ X.Covers (f + b) a := by
  have ha : X.IsSegment a := G.segment 0
  have span := G.spans_two.of_not_negligible G.first ha hb free
  obtain ⟨C, le⟩ := G.spans_two.exists_le G.first ha hb base
  have cover := span.covers (G.first.convex.add hb.convex) ha.convex X.isBig_first (add_right_comm f a b ▸ le)
  have z := add_nonneg G.first.1 hb.1
  have theta : X.HasTheta (f + a) := by simpa using G.theta
  exact ⟨⟨G.inscribes, G.fibre, by simpa, by simpa, by
    simpa using theta.trans (((Covers.of_le (v := f) (c := 1) z (zero_mem _) (by simpa using hb.1)).add cover).negligible z) (add_nonneg G.first.1 ha.1) z⟩, cover⟩

theorem subsingleton (mu : u ∈ X.charted) (mv : v ∈ X.charted) (bu : X.Negligible (f + a) |u|) (bv : X.Negligible (f + a) |v|) (le : a ≤ c • |v|) :
    {ε : ℝ | ¬X.IsGrid f ![|u - ε • v|]}.Subsingleton := fun x p y q => by_contra fun ne => by
  have bad {ε : ℝ} (no : ¬X.IsGrid f ![|u - ε • v|]) : X.Negligible f |u - ε • v| := by_contra fun free => no
    (G.exchange (isSegment_abs (sub_mem mu (Submodule.smul_mem _ _ mv))) ((bu.add (bv.smul (by simpa using G.nonneg) (abs_nonneg v) |ε|)).mono
      fun p => by simpa using abs_sub (u p) (ε * v p)) free).1
  refine G.not_negligible (.mono (.smul (v := |v|) ((((bad p).add (bad q)).smul G.first.1 (add_nonneg (abs_nonneg _) (abs_nonneg _)) |y - x|⁻¹).mono fun p => ?_)
    G.first.1 (abs_nonneg v) c) le)
  exact (le_inv_mul_iff₀ (abs_sub_pos.2 (.symm ne))).2 ((abs_sub ..).trans_eq' (by simp [← abs_mul, sub_mul]))

theorem eventually (mu : u ∈ X.charted) (mv : v ∈ X.charted) (bu : X.Negligible (f + a) |u|) (bv : X.Negligible (f + a) |v|) (le : a ≤ c • |v|) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, X.IsGrid f ![|u - ε • v|] :=
  (nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0) (G.subsingleton mu mv bu bv le).finite

end IsGrid
end FormsAsCovers.Summit.Model
