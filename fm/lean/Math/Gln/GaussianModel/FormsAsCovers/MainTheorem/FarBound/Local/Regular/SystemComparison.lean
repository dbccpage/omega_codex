import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.MonomialVolume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.TrimmedRays

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Toric (points)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {D E U : P → ℝ} {δ δ' r r' c ρ : ℝ}

def Spans (a : ι → ℕ × ℕ → X.F) (Q : ι → ∀ n, Val (X.E n) → ℝ) (ρ : ℝ) : Prop := ∃ E R, X.Near E R ∧ 0 < X.vol E ∧
  ∃ δ > 0, ∀ η > 0, ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, ∀ᶠ m in late, letI N := comb (a · i) fun j => X.tailChartSectionSet (Q j) (i.1, m)
    ¬HasFewFunctions X.k δ (ρ * X.tailChartUnit (i.1, m)) N ∧ Close X.k η (η * X.tailChartUnit (i.1, m)) N (od '' X.tailChartSectionSet R (i.1, m))

theorem spans_one {Q} (q : X.Near D Q) (p : 0 < ρ) (lt : ρ < X.vol D) : Spans (X := X) (fun (_ : Unit) _ => 1) (fun _ => Q) ρ :=
  let ⟨δ, z, l⟩ := exists_pos_mul_lt (sub_pos.2 lt) (X.vol D)
  ⟨D, _, q, p.trans lt, δ, z, fun η z => (eventually_eventually_of_eventually (pad_low (δ := δ) (r := ρ) q (by linarith))).mono fun i h => h.mono fun m h => by
    rw [comb_one]
    exact ⟨mt (·.of (.under_move_image odd ((X.chart _).variety.finite_pad ..))) h,
      (close_of_share (y := 0) le_sup_left).weaken (by simp [z.le]) (mul_pos z (tailChartUnit_pos _)).le⟩⟩

structure Terms where
  I : Type
  l : Ultrafilter I
  κ : I → ℝ
  pos (q) : 0 < κ q

namespace Terms

variable (T : Terms) (K : Type) [OpField K] [Consts K X.F] (M M' : T.I → Set X.F)

def Row (δ r : ℝ) (D : P → ℝ) : Prop := ∀ᶠ V in X.systems D, ∀ᶠ q in T.l, HasFewFunctions K δ (r * T.κ q) (tens V (M q))
def IsFinite : Prop := ∀ ⦃D⦄, IsConvex D → ∃ r, ∀ δ > 0, T.Row K M δ r D
def rank (D : P → ℝ) : ℝ := sInf {r | ∀ δ > 0, T.Row K M δ r D}

def Image (a : ι → ℕ × ℕ → X.F) (δ r : ℝ) (D : ι → P → ℝ) : Prop :=
  ∃ ε > 0, ∀ᶠ i in iteratedPairUltrafilter, ∀ V : ι → _, (∀ j, X.IsSystem ε (D j) (V j)) → ∀ᶠ q in T.l, HasFewFunctions K δ (r * T.κ q) (tens (comb (a · i) V) (M q))

def Moves (U : P → ℝ) : Prop := ∃ Q, X.Near U Q ∧ ∀ᶠ n in late, ∀ ψ ∈ points (Q n), ∀ᶠ q in T.l, ∀ z ∈ M q, (X.chart n).x ψ * z ∈ M' q

variable {T K M M'}

theorem Row.weaken (h : T.Row K M δ r D) (l : δ ≤ δ') (k : r ≤ r') : T.Row K M δ' r' D :=
  Eventually.mono h fun _ h => h.mono fun q h => h.weaken l (mul_le_mul_of_nonneg_right k (T.pos q).le)

theorem Row.nonneg (h : T.Row K M δ r D) : 0 ≤ r := by
  obtain ⟨ε, p, h⟩ := (hasBasis_systems D).eventually_iff.1 h
  obtain ⟨-, σ, m, y, a, b, -⟩ := isSystem_one (X := X) p
  obtain ⟨q, h⟩ := (@h ∅ ⟨finite_empty, σ, m, y, a, b, by simp⟩).exists
  exact nonneg_of_mul_nonneg_left h.1 (T.pos q)

theorem rank_nonneg : 0 ≤ T.rank K M D := Real.sInf_nonneg fun _ h => (h 1 one_pos).nonneg

theorem rank_le (h : ∀ s > r, ∀ δ > 0, T.Row K M δ s D) : T.rank K M D ≤ r :=
  le_of_forall_gt_imp_ge_of_dense fun s l => csInf_le ⟨0, fun _ h => (h 1 one_pos).nonneg⟩ (h s l)

theorem IsFinite.row (f : T.IsFinite K M) (c : IsConvex D) (l : T.rank K M D < r) (p : 0 < δ) : T.Row K M δ r D :=
  let ⟨_, h, l⟩ := exists_lt_of_csInf_lt (f c) l; (h δ p).weaken le_rfl l.le

theorem exists_low (l : r < T.rank K M D) : ∃ δ > 0, ¬T.Row K M δ r D := by
  by_contra! h; exact l.not_ge (rank_le fun _ l δ p => (h δ p).weaken le_rfl l.le)

theorem not_row (h : ¬T.Row K M δ r D) : ∃ᶠ V in X.systems D, ∀ᶠ q in T.l, ¬HasFewFunctions K δ (r * T.κ q) (tens V (M q)) :=
  (not_eventually.1 h).mono fun _ => Ultrafilter.eventually_not.2

theorem Moves.refl : T.Moves M M 0 := ⟨0, .zero, .of_forall (by simp)⟩

theorem Row.image (h : T.Row K M δ r D) : T.Image K M (fun (_ : Unit) _ => 1) δ r fun _ => D :=
  ((hasBasis_systems D).eventually_iff.1 h).imp fun _ h => ⟨h.1, .of_forall fun _ V v => comb_one (A := V ()) ▸ h.2 ((v ()).move odd)⟩

theorem exists_split {n Q R} {S : Set (X.E n)} (q : IsPolytope Q) (p : IsPolytope R) (f : S.Finite) (sub : S ⊆ points (Q + R))
    (h : ∀ ψ ∈ points R, ∀ᶠ q in T.l, ∀ z ∈ M q, (X.chart n).x ψ * z ∈ M' q) :
    ∃ S' ⊆ points Q, S'.Finite ∧ ∀ᶠ q in T.l, (X.chart n).x '' S ⊆ shifts (M q) (M' q) * (X.chart n).x '' S' := by
  choose! a i b j e using fun ψ (m : ψ ∈ S) => mem_add.1 (Toric.points_add q p ▸ sub m)
  refine ⟨a '' S, image_subset_iff.2 i, f.image a, (f.eventually_all.2 fun ψ m => h _ (j ψ m)).mono fun _ h => image_subset_iff.2 fun ψ m => ?_⟩
  exact ⟨_, ⟨(X.chart n).variety.ev_x _, (X.chart n).variety.oddEmbedding_variety_scalar _, h ψ m⟩, _, ⟨_, ⟨ψ, m, rfl⟩, rfl⟩,
    ((X.chart n).x.map_add_eq_mul ..).symm.trans (by rw [add_comm, e ψ m])⟩

variable (T M) in
def Small (c : ℝ) : Prop := ∃ E, IsConvex E ∧ ∀ ⦃D⦄, IsConvex D → T.rank X.k M D ≤ c * X.vol (D + E)

theorem Moves.small [Finite ι] {a : ι → _} {D : ι → _} {Q : ι → _} (moves : T.Moves M M' U) (fin : ∀ᶠ q in T.l, (M q).Finite) (q : ∀ j, X.Near (D j) (Q j))
    (spans : ∀ R, X.Near U R → Spans a (Q · + R) ρ) (h : ∀ δ > 0, T.Image X.k M' a δ r D) (c0 : 0 < c) (ρ0 : 0 < ρ) (lt : r < c * ρ) : T.Small M c := by
  obtain ⟨τ, l, lt⟩ := exists_between (max_lt c0 ((div_lt_iff₀ ρ0).2 lt))
  obtain ⟨τ0, l⟩ := max_lt_iff.1 l
  obtain ⟨s, l, gap⟩ := exists_between (max_lt ρ0 ((div_lt_comm₀ ρ0 τ0).1 l))
  rw [max_lt_iff, div_lt_iff₀ τ0] at l
  obtain ⟨Q', near, moves⟩ := moves
  obtain ⟨E, R, e, big, δ, δ0, spans⟩ := spans _ near
  obtain ⟨J, tri⟩ := exists_triangle X.k X.F ι δ0 ((one_lt_div τ0).2 lt)
  refine ⟨E, e.1, fun H cH => rank_le fun w large θ θ0 => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ x, w = c * x := ⟨w / c, by field_simp⟩
  obtain ⟨⟨v, low, large⟩, η, η0, tri⟩ := And.intro (exists_between (lt_of_mul_lt_mul_left large c0.le)) (tri θ θ0)
  obtain ⟨ε, ε0, h⟩ := h η η0
  have split (j) : ∀ᶠ i in iteratedPairUltrafilter, ∃ N, X.IsSystem ε (D j) (copies N J) ∧ ∀ᶠ q in T.l, X.tailChartSectionSet (Q j + Q') i ⊆ shifts (M q) (M' q) * N := by
    refine eventually_pair_iff_eventually_eventually.2 ((moves.and ((q j).eventually_sections (tendsto_systems.1 (systems_copies tendsto_id J) ε ε0))).mono fun n h => ?_)
    let Y := (X.chart n).variety
    filter_upwards [Y.axioms.narrow.eventually (Y.eventually_mul (D := 0) ((zero_add (Q j n)).symm ▸ h.2))] with m k
    obtain ⟨S, sub, f, h⟩ := exists_split ((q j).2 n) (near.2 n) (Y.finite_grid m (Q j n + Q' n)) (fun _ m => m.2) h.1
    refine ⟨_, scalars_mem Y.toPads f sub k, h.mono fun _ h => (mul_subset_mul_right h).trans ((mul_assoc ..).le.trans (mul_subset_mul_left ?_))⟩
    exact mul_subset_iff.2 (forall_mem_image.2 fun φ m b k => ⟨b, k, _, ⟨φ, m, rfl⟩, (Y.commute_x φ b).symm⟩)
  filter_upwards [pad_absorbs e big cH low (half_pos η0), systems_finite H] with W few fW
  obtain ⟨u, u0, size⟩ := exists_real fW (ideal X.k 0)
  obtain ⟨β, β0, tiny⟩ := exists_pos_mul_lt (sub_pos.2 large) u
  obtain ⟨i, h, rest, few, split⟩ := (h.and ((spans _ (lt_min (half_pos η0) (lt_min β0 (sub_pos.2 gap)))).and ((eventually_eventually_of_eventually few).and (eventually_eventually_of_eventually (eventually_all.2 split))))).exists
  obtain ⟨m, ⟨no, close⟩, few, split⟩ := (rest.and (few.and split)).exists
  choose N system split using split
  have κ0 := tailChartUnit_pos (X := X) (i.1, m)
  have f (Q) : (X.tailChartSectionSet Q (i.1, m)).Finite := (X.chart _).variety.finite_pad ..
  replace few := few.of (.comm (f R) fW)
  have all := (few.of ((Under.move odd (f R)).tens_right W)).close (close_tens (close.weaken (min_le_left ..)
    (mul_le_mul_of_nonneg_right (show _ ≤ β by simp) κ0.le)) ⟨u0, 0, norm_zero.le, size.le⟩)
  filter_upwards [h _ system, eventually_all.2 split, fin] with q h split fin
  have := T.pos q
  refine HasFewFunctions.of ?_ (.comm fW fin)
  refine (tri (r := s * X.tailChartUnit (i.1, m)) (c := (ρ - s) * X.tailChartUnit (i.1, m)) (w := w * X.tailChartUnit (i.1, m)) (τ := τ * T.κ q / X.tailChartUnit (i.1, m))
    (fun _ => f _) (f R) fin fW (mul_pos l.1 κ0).le (by rwa [← add_mul, add_sub_cancel]) (close.weaken (by grind) (by gcongr; simp)) (few.weaken (by linarith) (by gcongr))
    (all.weaken (by linarith) (by nlinarith)) (h.of (.of_subset (tens_of_shifts (shifts_comb fun j => shifts_copies (split j) J)))) (by field_simp; linarith)).weaken
    le_rfl ?_
  generalize X.tailChartUnit (i.1, m) = κ at κ0
  exact le_of_eq (by field_simp)

theorem exists_uniform (lim : Tendsto M T.l (X.systems E)) (e : IsConvex E) (cv : IsConvex D) (c0 : 0 < c) (lt : c * X.vol (D + E) < T.rank X.k M D) :
    ∃ η > 0, ∀ ⦃M' U H r⦄, T.Moves M M' U → IsConvex H → T.Row X.k M' η r (H + D) → c * X.vol (H + U) ≤ r := by
  replace e := Divisors.add_mem cv e
  obtain ⟨s, l, lt⟩ := exists_between lt
  obtain ⟨δ, δ0, no⟩ := exists_low lt
  have v0 := Free.vol_nonneg X e
  have s0 : 0 < s := l.trans_le' (by positivity)
  obtain ⟨τ, l, lt⟩ := exists_between (show X.vol (D + E) / s < 1 / c by field_simp; linarith)
  have τ0 : 0 < τ := l.trans_le' (by positivity)
  obtain ⟨⟨v, low, l⟩, θ, lt, θ1⟩ := And.intro (exists_between ((div_lt_iff₀ s0).1 l)) (exists_between ((lt_div_iff₀ c0).1 lt))
  have θ0 : 0 < θ := lt.trans' (by positivity)
  obtain ⟨J, tri⟩ := exists_triangle X.k X.F Unit δ0 ((one_lt_div (by positivity)).2 lt)
  obtain ⟨η, η0, tri⟩ := tri _ (sub_pos.2 θ1)
  refine ⟨η, η0, fun M' U H r ⟨Q', near, moves⟩ cH row => not_lt.1 fun small => ?_⟩
  obtain ⟨⟨Q, q⟩, ε, ε0, row⟩ := And.intro (X.exists_near cH) ((hasBasis_systems _).eventually_iff.1 row)
  obtain ⟨n, moves, exact, small⟩ := (moves.and ((q.eventually_sections (eventually_isSystem H (half_pos ε0))).and
    ((q.add near).tendsto.eventually_const_lt ((div_lt_iff₀' c0).2 small)))).exists
  let Y := (X.chart n).variety
  obtain ⟨t, t0, thin⟩ := (nhdsGT_basis 0).eventually_iff.1 ((X.tendsto_vol (isBig_chart X n).1 e).eventually_lt_const low)
  obtain ⟨t, t0, le⟩ := exists_rat_btwn t0
  obtain ⟨S, sub, net⟩ := Y.exists_cover (Q n + Q' n) t0
  obtain ⟨R, pad, gen⟩ := exists_generated ((q.add near).2 n) (Y.polytope.ratCast_smul (mod_cast t0.le : 0 ≤ t)) S.finite_toSet net
  obtain ⟨S', sub, f, split⟩ := exists_split (q.2 n) (near.2 n) S.finite_toSet sub moves
  obtain ⟨β, β0, few⟩ := (hasBasis_systems _).eventually_iff.1 ((systems_copies tendsto_id J).eventually
    (pad_absorbs (r := v) pad ((isBig_chart X n).smul t0).3 e (by rw [add_comm]; exact thin ⟨t0, le⟩) η0))
  obtain ⟨V, no, a, b⟩ := ((not_row no).and_eventually ((eventually_isSystem D (half_pos ε0)).and (eventually_isSystem D (half_pos β0)))).exists
  obtain ⟨k, no, row, split, m⟩ := (no.and ((row ((IsSystem.tens (scalars_mem Y.toPads f sub exact) a).mono (add_halves ε).le)).and
    (split.and (tendsto_systems.1 lim _ (half_pos β0))))).exists
  replace b := (b.tens m).mono (add_halves β).le
  obtain ⟨i, few, gen⟩ := ((few b).and (gen (δ := 1 - θ) (r := θ * (r / c)) (by rw [sub_sub_cancel, ← X.vol_eq ((q.add near).2 n)]; gcongr))).exists
  have := T.pos k; have := tailChartUnit_pos (X := X) i
  have fS := S.finite_toSet.image (X.chart n).x; have fR : (X.tailChartSectionSet R i).Finite := (X.chart _).variety.finite_pad ..
  exact gen <| ((tri.plain (τ := τ * X.tailChartUnit i / T.κ k) b.1 fR fS (by positivity) no
    (row.of (((Under.comm b.1 fS).left (.assoc ..)).left (.of_subset (tens_of_shifts (shifts_tens split))))) few (by field_simp; linarith)).of (.comm fS fR)).weaken
    le_rfl (le_of_eq (by field_simp))

theorem Small.rank_le (h : T.Small M c) (fin : T.IsFinite X.k M) (lim : Tendsto M T.l (X.systems E)) (e : IsConvex E) (cv : IsConvex D) (c0 : 0 < c) :
    T.rank X.k M D ≤ c * X.vol (D + E) := not_lt.1 fun lt => by
  obtain ⟨⟨ε, ε0, l⟩, U, u, h⟩ := And.intro (exists_pos_mul_lt (sub_pos.2 lt) (X.vol (D + E))) h
  obtain ⟨η, η0, k⟩ := exists_uniform lim e cv (add_pos c0 ε0) (by linarith)
  replace u := Divisors.add_mem cv u
  refine (mul_lt_mul_of_pos_right (lt_add_of_pos_right c ε0) X.vol_first).not_ge <|
    ge_of_tendsto ((X.tendsto_vol u X.isConvex_first).const_mul c) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => ?_
  have z := inv_pos.2 p; have w := Divisors.smul_mem z.le X.isConvex_first
  have := (le_of_forall_gt_imp_ge_of_dense fun _ l => k .refl w (fin.row (Divisors.add_mem w cv) l η0)).trans (h (Divisors.add_mem w cv))
  rw [show t⁻¹ • X.first + D + U = t⁻¹ • (t • (D + U) + X.first) by rw [smul_add, inv_smul_smul₀ p.ne']; abel, add_zero, Free.vol_smul X X.isConvex_first z.le,
    Free.vol_smul X (Divisors.add_mem (Divisors.smul_mem p.le u) X.isConvex_first) z.le] at this
  exact le_of_mul_le_mul_left (by linarith) (pow_pos z d)

end Terms

end FormsAsCovers.Summit.Far.Regular
