import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ClassFormula
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Tubes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.TubeEdges

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (Sound Pointwise IsStep wider long)
open FormsAsCovers.Infinity.True.Wall (Data)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole isWhole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X)
variable {P : Type} {T : Sheaves P} {E G u : P → ℝ} {Θ : Tests.Poly P} {a c δ : ℝ}

theorem abs_mul_le_cone {Q χ M} (h : NormOn T Q Θ a) (e : T.Eff E) (p : 0 < δ) (d : T.Dom 1 (δ • E)) (t : T.IsTest (fun _ => True) c χ) (q : Q (T.cone (δ • E) M)) :
    δ * |T.op (X E * Θ) χ M| ≤ a * (T.price 1 * c) * T.mass (T.cone (δ • E) M) := by
  have t' := (normLE_todd_log le_rfl d).1 thick_top t
  have x : T.op (X (δ • E)) (T.op Θ χ) = T.act (1 - T.shift (-(δ • E))) (T.op Θ (T.act (T.todd (δ • E)) χ)) := by
    rw [op_X, op_apply]; simp only [← Module.End.mul_apply, ← map_mul, Sheaves.log]; congr 2; ring
  refine le_of_eq_of_le ?_ (h t' q)
  conv_lhs => rw [← abs_of_pos p, ← abs_mul, op_mul, ← thick_top.op_X_smul (thick_top.exists_op t Θ).choose_spec trivial e.1, x]
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, act_shift (neg_mem d.div), Module.End.one_apply,
    thick_top.additive_op t'.additive Θ (T.ext_cone ⟨d.div, smul_nonneg p.le e.2⟩ M) trivial trivial trivial, add_sub_cancel_left]

section
variable {Y : Space P} {F : Setup Y} {m q : ℕ} {Z : Y.Convex} {τ V W D : P → ℝ} {π : Patches P} {K B ε : ℝ}

theorem eventually_tail {Φ} (s : Sound q (wider F) Z τ V W D π K) (pt : Pointwise m (wider F) Z τ V W π Φ) {l : ℕ → ℕ} {ξ : ℕ → Tests.Poly P} (pB : 0 < B)
    (h : ∀ j, j ≤ l j ∧ ξ j ∈ (wider F).polys ∧ ξ j ∈ shallow Y F.z W (2 * l j + 4) ∧ IsStep (wider F) Z W D π B (l j) (ξ j)) (pε : 0 < ε) :
    ∀ᶠ I : ℕ in atTop, ∀ᶠ T in F.theories, ∀ t, IsLong F τ W D (fun _ : Unit => Z.1) K T t →
      ∀ᶠ j in atTop, NormOn T (T.LiesOn (W - (l j : ℝ) • F.z)) (ξ j + π.upto D (2 * l j + 5) - π.upto D I) (ε * t) := by
  have := local_to_sheaf_const_pos (wider F); have band := s.band
  let b (i : ℕ) : ℝ := (i + 2) ^ (q + q) * (|K| * (2 * fee (wider F) + 2))
  have sum : Summable fun i => |π.c i| * b i := by simpa only [mul_assoc] using (s.summable (q + q)).mul_right (|K| * (2 * fee (wider F) + 2))
  obtain ⟨A, first⟩ := sum.vanishing (Iic_mem_nhds (show 0 < ε / 3 by positivity))
  filter_upwards [tendsto_finset_range.eventually_ge_atTop A] with I big
  filter_upwards [Infinity.True.Wall.theories_wider (eventually_countable_forall.2 fun i => (s.tidy.bounded_cycle i).norm.and (s.deepNorm pt i)),
    Infinity.True.Wall.of_long (Z := Z) (c := 1) fun N => eventually_countable_forall.2 fun j => normOn_of_based (F := long N (wider F) Z) (K := K) (u := Empty.elim) (b := B / (l j + 2))
      (Infinity.True.polys_long (h j).2.1) nofun (concave_deep band (l j)) (band.deep (l j)) s.div.1 le_rfl (by positivity)
      fun U _ d => based_of_norm le_rfl ((h j).2.2.2.1 N U (d.mono fun _ => sub_pos.1)),
    F.rich (eventually_countable_forall.2 fun j => (band.abs_le_on (concave_deep band (l j)) (sub_le_self _ (smul_nonneg (l j).cast_nonneg F.nonneg))).and
      (eventually_null (Ideal.mem_iInf.1 (h j).2.2.1 ⟨W - ((2 * l j + 4 : ℕ) : ℝ) • F.z, fun p q _ => by simpa using q.le⟩) (band.deep _)))] with T patch top low t long
  have pt := long.pos; have := long.rules.pos; have := T.cost_cut_constant_pos le_rfl
  obtain ⟨_, -, top⟩ := top t pt long.le_one (by simpa using long.base ())
  obtain ⟨J, tail⟩ := (s.tidy.summable.mul_right ((wider F).R * fee (wider F))).vanishing (Iic_mem_nhds (show 0 < ε / 3 * t by positivity))
  filter_upwards [(tendsto_atTop_mono (h · |>.1) tendsto_id).eventually ((J.eventually_all.2 fun i _ => (patch i).2 t ⟨long.1, long.2, long.3, long.4, long.5, long.6, long.7, nofun⟩).and
    ((eventually_ge_atTop I).and (((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_div_atTop (T.cost 1 ^ 2 * K * 2 * B)).eventually_le_const
      (show 0 < ε / 3 * t by positivity))))] with j ⟨deep, late, small⟩ c χ test M on
  have := test.nonneg; have := T.mass_nonneg M
  have x := (low j).1 (2 * l j + 4) _ (K * (2 * (B / (l j + 2))) * c) (by positivity) (thick_top.additive_op test.1 (ξ j)) (fun N on x => x.elim
    (fun z => by simpa using top j long.shallow t pt nofun test ⟨z, on, fun _ _ => id⟩)
    fun d => by have := T.mass_nonneg N; rw [(low j).2 (test.mono (by simp)) d, abs_zero]; positivity) M on
  rw [add_sub_assoc, Patches.upto, Patches.upto, ← sum_sdiff_eq_sub (range_mono (by omega))]
  simp only [map_add, LinearMap.add_apply, Pi.add_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  grw [abs_add_le, abs_sum_le_sum_abs, ← sum_inter_add_sum_sdiff _ J, x]
  refine (add_le_add (b := ε / 3 * t * c * T.mass M) ?_ (add_le_add (b := ε / 3 * t * c * T.mass M) (d := ε / 3 * t * c * T.mass M) ?_ ?_)).trans_eq (by ring)
  · grw [← small]; apply le_of_eq; ring
  · grw [← Set.mem_Iic.1 (first ((range (2 * l j + 5) \ range I) ∩ J) (sdiff_disjoint.mono inter_subset_left big))]
    simp only [sum_mul]
    exact sum_le_sum fun i m => by
      grw [abs_mul, deep i (mem_inter.1 m).2 test ⟨on.mono fun p _ => sub_le_self _ (mul_nonneg (l j).cast_nonneg (F.nonneg p)), on⟩]; apply le_of_eq; ring
  · grw [← Set.mem_Iic.1 (tail ((range (2 * l j + 5) \ range I) \ J) sdiff_disjoint)]
    simp only [sum_mul]
    exact sum_le_sum fun i _ => by grw [abs_mul, op_apply, ((patch i).1 thick_top test).le trivial]; apply le_of_eq; ring

end

variable [Divisors P] (S : Data (whole P))

def beyond (E : P → ℝ) (l : ℕ) : P → ℝ := E ⊓ (l + 1 : ℝ) • (S.deep l ⊔ 0)

variable (u) in
def mild : Submodule ℝ (ℕ → Tests.Poly P) where
  carrier := {θ | (∀ a > 0, ∀ᶠ x in S.late, ∀ χ, x.T.IsTest (fun _ => True) 1 χ → ∀ M, x.T.LiesOn S.F.z M → |x.T.op (θ x.l) χ M| ≤ a * (x.s * x.T.mass M)) ∧
    ∃ b ≥ 0, ∀ᶠ x : Infinity.True.Wall.Scale P in S.late, ∀ᶠ δ in 𝓝[>] 0, ∀ χ, x.T.IsTest (fun _ => True) 1 χ → ∀ M, |x.T.op (θ x.l) χ M| ≤ b * (x.s * Near.slope x.T δ M u)}
  zero_mem' := ⟨fun a p => S.isLong.mono fun x h χ _ M _ => by have := h.pos; have := x.T.mass_nonneg M; simp; positivity, 0, le_rfl, by simp⟩
  add_mem' := fun ⟨h, b, p, x⟩ ⟨k, b', p', y⟩ => ⟨fun a p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h χ t M on => by
      grw [Pi.add_apply, map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h.1 χ t M on, h.2 χ t M on]; linarith,
    b + b', by positivity, (x.and y).mono fun _ h => (h.1.and h.2).mono fun _ h χ t M => by
      grw [Pi.add_apply, map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h.1 χ t, h.2 χ t, add_mul]⟩
  smul_mem' c θ := fun ⟨h, b, p, x⟩ => ⟨fun a p => ((h (a / (|c| + 1)) (by positivity)).and S.isLong).mono fun x h χ t M on => by
      grw [Pi.smul_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, (lt_add_one |c|).le, h.1 χ t M on]; apply le_of_eq; field_simp,
    |c| * b, by positivity, x.mono fun _ h => h.mono fun _ h χ t M => by grw [Pi.smul_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, h χ t, mul_assoc]⟩

variable {S}

theorem beyond_div (d : E ∈ (whole P).Div) (l) : beyond S E l ∈ (whole P).Div := inf_div d (Submodule.smul_mem _ _ (sup_div (S.band.deep l) (zero_mem _)))

theorem exists_beyond (d : E ∈ (whole P).Div) : ∃ q : ℕ, ∀ᶠ x in S.late, x.T.Dom ((x.l + 2) ^ q) (beyond S E x.l) := by
  have two (l : ℕ) : (2 : ℝ) ≤ l + 2 := by simp
  obtain ⟨M, pM, w, z⟩ := ((eventually_ge_atTop 0).and ((Copy.eventually_domLE (isWhole.div.1 S.band.dW)).and (Copy.eventually_domLE (isWhole.div.1 S.band.dz)))).exists
  have line : Infinity.True.Grows (fun l : ℕ => l + 2) fun l p => (l + 1) * (l * S.F.z p - S.W p) :=
    Infinity.True.grows_of two (Infinity.Polar.convex_divisor_aux_of_bounded fun R => R * (R * M + M)) fun l =>
      (((z.const_mul l).sub w).const_mul (l + 1)).mono (by rw [abs_of_nonneg (by positivity), Nat.abs_cast]; gcongr <;> simp)
  have all : Infinity.True.Grows (fun l : ℕ => l + 2) (beyond S E) := Infinity.True.grows_inf two (Infinity.True.grows_const two (isWhole.div.1 d)) <|
    Eventually.mono (Infinity.True.grows_inf two line (Infinity.True.grows_const two .zero)) fun _ h l => by
      convert (h l).neg using 1; ext; simp [← max_neg_neg, ← mul_neg, mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ l + 1 by positivity)]
  obtain ⟨H, h, c⟩ := ((all.eventually two Infinity.Polar.summable_squares).and Infinity.Polar.eventually_convex).exists
  obtain ⟨q, h⟩ := h.exists
  refine ⟨q + 1, S.F.rich ?_⟩
  filter_upwards [eventually_nef (Y := whole P) c, eventually_countable_forall.2 fun l => Space.Dominates.eventually (Y := whole P) ⟨(h l).1, (h l).2⟩] with T nef dom _ _ _
  obtain ⟨R, big⟩ := T.absorbs nef
  refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop R).mono fun l le => dom l _ ?_
  convert T.Nef.smul_mem (show (0 : ℝ) ≤ (l + 2) ^ q by positivity) (add_mem big (T.Nef.smul_mem (show 0 ≤ l + 2 - R by linarith) T.nef)) using 1
  module

theorem mem_mild (h : S.IsEdge G Θ) (d : E ∈ (whole P).Div) (du : u ∈ (whole P).Div) (p : 0 ≤ E) (le : E ≤ G) (low : E ≤ u) : (fun l => X (beyond S E l) * Θ) ∈ mild u S := by
  have pos l : 0 ≤ beyond S E l := le_inf p (smul_nonneg (by positivity) le_sup_right)
  have eff := S.rich (eventually_countable_forall.2 fun l => eventually_div (beyond_div (S := S) d l))
  have cone {T : Sheaves P} {l} {δ c : ℝ} (e : beyond S E l ∈ T.Div) (pδ : 0 < δ) (small : δ ≤ c / 2) M :
      T.Kills (c • G) (T.cone (δ • beyond S E l) M) ∧ T.LiesOn (S.deep l) (T.cone (δ • beyond S E l) M) := by
    have e : T.Eff (δ • beyond S E l) := ⟨T.Div.smul_mem (δ : ℝ) e, smul_nonneg pδ.le (pos l)⟩
    refine ⟨T.kills_mono (T.kills_cone e M) fun p _ => ?_, liesOn_sup_zero ▸ (((liesOn_cone e M).of_smul pδ.le).mono fun _ _ => min_le_right ..).of_smul (c := l + 1)⟩
    have a : beyond S E l p ≤ G p := inf_le_left.trans (le p); have b : 0 ≤ beyond S E l p := pos l p
    dsimp; nlinarith
  have := local_to_sheaf_const_pos S.F
  constructor
  · intro a pa
    obtain ⟨⟨q, dom⟩, c, pc, -, firm⟩ := And.intro (exists_beyond (S := S) d) (S.exists_eventually_kills_and_firm h.tame h.nonneg one_pos)
    obtain ⟨δ, pδ, one, small⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ c / 2 := ⟨_, lt_min one_pos (half_pos pc), min_le_left .., min_le_right ..⟩
    filter_upwards [h.infinity q (a * δ / fee S.F ^ 2) (by positivity), dom, firm, S.isLong, S.theories (price_eventually_theory_constants_eq S.F)] with x tiny dom firm long price χ t M on
    have big : (1 : ℝ) ≤ (x.l + 2) ^ q := one_le_pow₀ (by linarith [x.l.cast_nonneg (α := ℝ)])
    have pη : 0 < δ / (x.l + 2) ^ q := by positivity
    have d := (dom.smul (abs_of_pos pη).le).mono ((div_mul_cancel₀ δ (by positivity)).trans_le one)
    have e : x.T.Eff _ := ⟨d.div, smul_nonneg pη.le (pos _)⟩
    obtain ⟨k, deep⟩ := cone dom.div pη ((div_le_self pδ.le big).trans small) M
    have := long.pos
    refine le_of_mul_le_mul_left ((abs_mul_le_cone tiny ⟨dom.div, pos _⟩ pη d t ⟨⟨(thick_liesOn _).cone e on, (firm k fun _ _ _ => id).2⟩, deep⟩).trans ?_) pη
    grw [mass_cone_le e le_rfl d, price.1]; apply le_of_eq; field_simp
    rw [price.1]; positivity
  obtain ⟨b, pb, c, pc, deep⟩ := h.deep
  refine ⟨2 * b * fee S.F * (1 + 2 ^ S.F.C), by positivity, ?_⟩
  filter_upwards [deep, eff, S.isLong, S.theories (price_eventually_theory_constants_eq S.F), S.rich (eventually_div du)] with x deep eff long price du
  obtain ⟨R, one, dom⟩ := exists_dom (eff x.l)
  filter_upwards [Ioc_mem_nhdsGT pc, Ioc_mem_nhdsGT (show 0 < 2 / R by positivity)] with δ ⟨pδ, small⟩ ⟨_, less⟩ χ t M
  have d : x.T.Dom 1 _ := (dom.smul (abs_of_pos (half_pos pδ)).le).mono (by grw [less]; apply le_of_eq; field_simp)
  have := long.pos
  refine le_of_mul_le_mul_left ((abs_mul_le_cone deep ⟨eff _, pos _⟩ (half_pos pδ) d t (cone (c := c) (eff _) (half_pos pδ) (by linarith) M)).trans ?_) (half_pos pδ)
  grw [price.1, long.rules.mass_cone (D' := δ • u) ⟨d.div, smul_nonneg (half_pos pδ).le (pos _)⟩ ⟨x.T.Div.smul_mem _ du, smul_nonneg pδ.le (p.trans low)⟩
    (fun p => by have a : beyond S E x.l p ≤ u p := inf_le_left.trans (low p); dsimp; nlinarith), d.neg.mass_le le_rfl, price.2, mass_cone_eq pδ]
  apply le_of_eq; ring

open NumberField FormsAsCovers.Near.Copy in
theorem eventually_isEdge {n j N d : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] {pr : P → Graph.Pair n} {W D ε δ t l K u}
    {T : Tubes j N d pr W D ε δ t l} (real : Infinity.True.Tubes.IsTrue K T u) (f : Parts n δ) (U : Flat.IsUnits fun p => (pr p).chain) (concavity : IsConvex (-W)) (C L) :
    ∀ᶠ H in Infinity.Polar.large P, ∀ S : Data (whole P), S.F.z = (fun p => (pr p).chain.z) → S.F.H = H → S.F.C = C → S.K = L → S.W = W →
      letI π := (T.copies f isWhole 0).patches (Infinity.True.Tubes.polyOf u)
      ∀ {m q Z V Φ}, Sound q S.F Z S.τ V S.W D π L → Pointwise m S.F Z S.τ V S.W π Φ → ∀ i, S.IsEdge (π.G i) (π.Θ i) := by
  obtain ⟨c, close⟩ := real.close
  have pos p := (pr p).chain.z_nonneg
  have up (q : Many n P j) := le_mul_of_one_le_left (pos q.2) (one_le_pow₀ (n := j) q.1.one_le)
  have tube := isTube_congr (isTube_mono (fun _ => Grand.Chain.z_nonneg _) (fun q => (Grand.Chain.smul_z ..).trans_le (up q)) T.data.tube)
    (u _).2 (u _).2 (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).1) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).2) fun _ _ => rfl
  obtain ⟨H₀, cH, edge⟩ := Infinity.True.Wall.exists_edge (Y := whole P) tube.edge real.thom ⟨Many.convex (convex_z U) le_rfl, fun q => (pos _).trans (up q), Many.convex_snd concavity⟩ C L
  let π := T.copies f isWhole 0
  have copies {v} (d : v ∈ (whole (Many n P j)).Div) := Infinity.True.Wall.eventually_tame isWhole (Set.range_subset_iff.2 fun i => (π.copy i).div d) (Set.countable_range _)
  filter_upwards [copies (Space.mem_div cH), copies tube.edge.div] with H t₀ tG S ez eH eC eK eW m q Z V Φ sound pt i
  obtain ⟨e, pe, -, ee⟩ := π.fibre i
  have tiny : S.Tiny (KilledByDominatedDivisor · 1 ((π.patches (Infinity.True.Tubes.polyOf u)).G i)) ((π.patches (Infinity.True.Tubes.polyOf u)).Θ i) := fun q a p =>
    (S.infinity (sound.bounded i).mem (sound.edge i).1 sound.band.concave sound.depth.2 (pt.decay i) q a p).mono fun x h _ _ t _ on =>
      h t ⟨⟨on.1.1, on.2.mono fun p _ => sub_le_self _ (mul_nonneg x.l.cast_nonneg (S.F.nonneg p)), fun _ k _ => (on.1.2.inherits k).liesOn⟩, on.2⟩
  exact ⟨tG _ eH ⟨i, rfl⟩, fun _ => tube.edge.nonneg _, (sound.bounded i).mem, tiny,
    edge S (π.copy i) pe (ee.trans (congrArg (e • ·) ez.symm)) eW.symm eC eK (t₀ _ eH ⟨i, rfl⟩) tiny⟩

end FormsAsCovers.Summit.Exact
