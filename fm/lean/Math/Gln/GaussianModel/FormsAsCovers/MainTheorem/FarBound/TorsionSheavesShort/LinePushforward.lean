import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CountableTestFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.DirectImage

section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Filter Topology
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Exact (Class point)
open FormsAsCovers.Summit.Near (hilbertOf)
open MvPolynomial (rename)

variable {P Q : Type} [Divisors P] [Divisors Q] {d e : ℕ} [NeZero d] [NeZero e] {V : P → ℝ} {σ : Q → P} {k : List (Class P × (P → ℝ))} {l : List (P → ℝ)}

theorem exact_pull {m} (each : ∀ x ∈ k, x.1.IsValid m ∧ HasSomeNorm d x.1 (point V x.2) ∧ HasSomeNorm e (x.1.pull σ) (point V x.2 ∘ σ)) (v : V ∈ (whole P).Div)
    (unit : ∀ υ ∈ k.map (·.2) ++ l, υ ∈ units P) (X : Summit.Model P d) (X' : Summit.Model Q e) : ∀ᶠ H in polars P, ∀ᶠ H' in polars Q,
      Matches X X' σ (Far.Prime.exact d V k l H) (Far.Prime.exact e (V ∘ σ) (k.map fun x => (x.1.pull σ, x.2 ∘ σ)) (l.map (· ∘ σ)) H') := by
  have var {u : P → ℝ} (h : u ∈ (whole P).Div) : (.X u : Tests.Poly P) ∈ MvPolynomial.supported ℝ (whole P).Div := MvPolynomial.X_mem_supported.2 h
  have vars (x) (i : x ∈ k) (j) := polars_vars ((each x i).1.poly (D := point V x.2)
    (Exact.point_div v (unit x.2 (List.mem_append_left _ (List.mem_map_of_mem i)))) (fun _ => le_max_right ..) j)
  have pts : points l ∈ MvPolynomial.supported ℝ (whole P).Div :=
    Subalgebra.list_prod_mem _ (List.forall_mem_map.2 fun υ i => var (unit_div (unit υ (List.mem_append_right _ i))))
  have last := polars_vars pts
  have right := eventually_theory (d := e) (V := V ∘ σ) (k := k.map fun x => (x.1.pull σ, x.2 ∘ σ)) fun _ m => by
    obtain ⟨x, i, rfl⟩ := List.mem_map.1 m
    dsimp only
    rw [point_pull]
    exact (each x i).2.2
  filter_upwards [eventually_theory (d := d) (V := V) (k := k) fun x i => (each x i).2.1,
    (eventually_all_finite k.finite_toSet).2 fun x i => eventually_countable_forall.2 (vars x i), last] with H left vars last
  filter_upwards [right] with H' right π eq Y Y' F E thick thick' rows
  obtain ⟨⟨T, χ, div, const, test, norm, _, -, all⟩, T', χ', div', const', test', norm', _, -, all'⟩ := And.intro (left Y (ample_polar Y)) (right Y' (ample_polar Y'))
  obtain ⟨⟨M, a, -⟩, M', b, -⟩ := And.intro (all F thick) (all' E thick')
  obtain ⟨_, t, _, t', p, q, u, v, w⟩ := lifts_pull (σ := σ) (M := M) (M' := M') π eq div div' test test' (by rw [← a, ← b, rows]) const const'
    fun x i => ⟨vars x i, norm x i, by simpa only [point_pull] using norm' (x.1.pull σ, x.2 ∘ σ) (List.mem_map_of_mem i)⟩
  simp only [Transport.value, Far.Prime.exact, LinearMap.comp_apply]
  rw [a, b, u, v, ← const, ← const']
  unfold hilbertOf
  rw [derive_eq div, derive_eq div', LinearMap.proj_apply, LinearMap.proj_apply]
  refine (congrFun (op_pull (σ := σ) π eq div div' p q w last) 0).trans ?_
  rw [Function.comp_apply, map_zero]
  refine congrArg (T'.op · t' _) ?_
  simp only [points, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun _ _ => MvPolynomial.rename_X ..)

end FormsAsCovers.Summit.Fibres
end

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s : ℝ}
  {mid : P → P}

theorem isValid_and_hasSomeNorm_of_mem_raw (sound : IsSound w) (s) (c : Pick w) : ∀ x ∈ raw s c.k, x.1.IsValid (frank G.n - 1) ∧ HasSomeNorm d x.1 (Exact.point (placeClassProfile w s) x.2) ∧
    x.2 ∈ Grand.Limit.units P := List.forall_mem_map.2 fun x m => by
  replace m : x.1 ∈ w.l := c.eq ▸ List.mem_map_of_mem m
  have unit := Submodule.smul_mem _ (exp s) (w.factors.each _ m).2.1
  refine ⟨(C.classes.far.valid x.2).pull (Basic.pulls w s m), ?_, unit⟩
  rw [← show C.classes.V ∘ (fun q => (place s x.1.1 q).1) = placeClassProfile w s from funext fun q => Near.band_eq_of_det_eq C.classes.outer ((w.factors.each _ m).2.2.2.1 q) _]
  exact hasSomeNorm (σ := place s x.1.1) (C.classes.far.exact x.2) sound.costs C.classes.far.convex (C.classes.far.dominates _ (.inl rfl)).convex ((Basic.pulls w s m).line unit)

omit [NeZero d] in
variable (w s) in
theorem band_mem_div : placeClassProfile w s ∈ (FormsAsCovers.Near.Copy.whole P).Div := Exact.div_of_concave (w.factors.pulls (Exact.pulls_place _ C.classes.outer.concave))

omit [NeZero d] in
theorem unscaledFamily_dom {S : Scale X} {b u} {θ : ℝ} (f : S.Fits b) (pos : 0 ≤ θ) (dom : (convex P).Dominates (θ • S.U.1) u) : (unscaledFamily f.family).Dom θ u := fun i => by
  obtain ⟨κ, κ0, k⟩ := f.ge
  change (convex P).Dominates (θ • (S.U.1 + S.N i • b)) ((1 : ℝ) • u)
  rw [one_smul]
  exact dom.mono (((((IsConvex.const_mul S.B.2 κ0.le).add k).const_mul (S.pos i).le).const_mul pos).congr fun _ => by dsimp; ring)

theorem eventually_exists_deep_test (sound : IsSound w) (c : Pick w) {l} (sub : l ⊆ spare w s) :
    ∀ᶠ S in scales X (pencils w), IsSaturatedBaseScale w s S → ∀ ⦃b⦄ (f : S.Fits b), ∃ a, f.family.Deep (test w s (raw s c.k) l S) (fun _ => ∅) a := by
  obtain ⟨B, tests, factors⟩ := ((eventually_exact d).and sound.eventually_factor).exists
  obtain ⟨k, same, each⟩ := factors s c.k c.eq
  filter_upwards [scales_polars (X := X) (Z := pencils w) (tests k (l := l) (fun υ m => unit_of_mem υ (List.mem_append_right _ (sub m))) (exp (s ^ 2))
    (Real.one_le_exp (sq_nonneg s)) 1 ⟨one_pos, le_rfl⟩)] with S tests heavy b f
  obtain ⟨κ, κ0, κ1, under⟩ : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ IsConvex (b - κ • S.B.1) := let ⟨κ, pos, k⟩ := f.ge
    ⟨min κ 1, by positivity, min_le_right .., ((IsConvex.const_mul S.B.2 (sub_nonneg.2 (min_le_left κ 1))).add k).congr fun _ => by dsimp; ring⟩
  have eq : units w s l = lines k l := congrArg (· ++ l) (by simpa [raw, ← c.eq, Function.comp_def] using (congrArg (List.map Prod.snd) same).symm)
  have more {u} (x : IsConvex (S.B.1 - u)) (i) : IsConvex (S.N i • b - (κ * S.N i) • u) :=
    ((under.add (x.const_mul κ0.le)).const_mul (S.pos i).le).congr fun _ => by dsimp; ring
  have plus (i) : IsConvex (S.N i • b) := Divisors.smul_mem (S.pos i).le f.convex
  have fits : f.family.Fits k l (exp (s ^ 2)) 1 κ := by
    refine ⟨⟨κ0, κ1⟩, fun y m i => ?_, fun υ m i => ?_⟩
    · obtain ⟨x, m, e⟩ := (each y m).2
      rw [(e 1).1, (e 1).2, show Exact.thin (P := Exact.Positions C.T.P C.k) 1 = id from funext fun _ => by simp [Exact.thin]]
      exact ⟨((heavy.factor x m).1.add ((plus i).const_mul (exp_pos (s ^ 2)).le)).congr fun _ => by dsimp; ring,
        ((more (heavy.factor x m).2 i).add S.U.2).congr fun _ => by dsimp; ring⟩
    replace m : υ ∈ units w s (spare w s) := List.mem_append.2 ((List.mem_append.1 (eq ▸ m : υ ∈ units w s l)).imp_right (sub ·))
    exact ⟨((((plus i).add S.U.2).const_mul (inv_pos.2 κ0).le).add ((convex_walls sound s _ (List.mem_append_right _ (List.mem_map_of_mem m))).const_mul (S.pos i).le)).congr
      fun _ => by dsimp; ring, (((more (heavy.line υ m) i).add S.U.2).const_mul (inv_pos.2 κ0).le).congr fun _ => by dsimp; field_simp; ring⟩
  rw [← same, ← Five.exact_eq_test f]
  exact ⟨_, Transport.Deep.of_linear fun ε p => ((tests (F := f.family) ⟨S.lim, fun _ => (Tests.Space.polar S.H).2⟩).norm fits ε p).imp fun _ h θ m =>
    (h θ m).mono fun _ h _ _ fine => h fine.thick fun _ => False.elim⟩

theorem IsMiddle.exists_join (middle : IsMiddle w mid) (sound : IsSound w) : ∃ U, IsConvex U ∧ ∀ (s) (c : Pick w), ∀ l ⊆ Joint.spare w s, ∀ᶠ S in scales X (pencils w),
    IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → ∀ ⦃b⦄ (f : S.Fits b), ∀ W ∈ S.base, ∀ a ≥ 0, ∀ n > (0 : ℕ),
      f.family.HasDeepNormOnLayer (test w s (raw s c.k) l S) (fun _ => {(n : ℝ)⁻¹ • majorant ∘ mid}) W a → f.family.HasDeepNormOnLayer (test w s (raw s c.k) l S) (fun _ => {majorant}) W (Family.singleCutConstant d * a) := by
  have pos : 0 < slight d / 4 := div_pos (slight_pos d) four_pos
  obtain ⟨R, low, e⟩ : ∃ R ∈ X.lows (pencils w), majorant ∘ mid + R = majorant := ⟨_, list_sum_mem (List.forall_mem_map.2 fun _ m => (Basic.line w m).2), middle.size⟩
  have cM : IsConvex (majorant ∘ mid) := middle.pulls Divisors.majorant_mem
  refine ⟨(slight d / 4)⁻¹ • (majorant ∘ mid + R), Divisors.smul_mem (inv_pos.2 pos).le (cM.add low.1), fun s c l sub => ?_⟩
  filter_upwards [eventually_exists_deep_test sound c sub, scales_base (.of_mem low)] with S crude mR fixed heavy b f W mW a a0 n n0 on
  have := heavy.countable
  have dom {u} (x : IsConvex u) (y : IsConvex (majorant ∘ mid + R - u)) : (unscaledFamily f.family).Dom (slight d / 4) u := unscaledFamily_dom f pos.le <|
    Tests.Space.Dominates.mono (H := majorant ∘ mid + R) ⟨(cM.add low.1).add x, y⟩ (by simpa only [smul_sub, smul_inv_smul₀ pos.ne'] using (convex P).Convex.smul_mem pos.le fixed)
  have := on_join (F := f.family) (M := majorant ∘ mid) S.lim mR a0 (fun q => (Divisors.majorant_pos (mid q)).le) low.2.1 (dom cM (by simpa using low.1)) (dom low.1 (by simpa using cM)) n0
    (crude heavy f).choose_spec mW on
  rwa [e] at this

variable {P' : Type} [Divisors P'] {d' : ℕ} [NeZero d'] {X' : Summit.Model P' d'} {w' : FactorWithLines C.pr C.total X'} {σ : P → P'}

variable (w w' σ) in
structure Omits : Prop where
  lifting : Lifting X' X σ
  base : w'.σ ∘ σ = w.σ
  factors : w'.l.map (Prod.map (· ∘ σ) id) = w.l
  tail : w'.spare.map (· ∘ σ) = w.spare.tail
  le : pencils w' ∘ σ ≤ pencils w

namespace Omits
variable (o : Omits w w' σ)
include o

omit [NeZero d] [NeZero d'] in
theorem spare_eq (s) : (spare w' s).map (· ∘ σ) = (spare w s).tail := by simp only [spare, ← List.map_tail, ← o.tail, List.map_map]; rfl

omit [NeZero d] [NeZero d'] in
theorem core_eq (s j M) : (core w' s (spare w' s) j ⊓ fibres w' M) ∘ σ = core w s (spare w s).tail j ⊓ fibres w M := by
  have e : ends (units w s (spare w s).tail) = ends (units w' s (spare w' s)) ∘ σ := .trans (by
    simp only [ends, units, ← o.spare_eq, ← o.factors, List.map_append, List.map_map]; rfl) (map_list_sum (LinearMap.funLeft ℝ ℝ σ) _).symm
  unfold core placeClassProfile fibres
  rw [e, ← o.base]; rfl

variable (sound : IsSound w) (sound' : IsSound w')
include sound sound'

theorem exists_pick (s) (c : Pick w) : ∃ c' : Pick w', (spare w' s).length + (raw s c'.k).length = (spare w s).tail.length + (raw s c.k).length ∧ ∀ᶠ H' in polars P', ∀ᶠ H in polars P,
    Matches X' X σ (Prime.exact d' (placeClassProfile w' s) (raw s c'.k) (spare w' s) H') (Prime.exact d (placeClassProfile w s) (raw s c.k) (spare w s).tail H) := by
  obtain ⟨c', e⟩ : ∃ c' : Pick w', c'.k.map (Prod.map (Prod.map (· ∘ σ) id) id) = c.k :=
    ⟨⟨w'.l.zip (c.k.map Prod.snd), List.map_fst_zip (by simpa using (congrArg List.length (o.factors.trans c.eq.symm)).le)⟩,
      by rw [← List.zip_map_left, o.factors, ← List.zip_of_prod c.eq rfl]⟩
  replace e : (raw s c'.k).map (fun x => (x.1.pull σ, x.2 ∘ σ)) = raw s c.k := by simp only [← e, raw, List.map_map, Function.comp_def, Exact.Class.pull_pull]; rfl
  have eV : placeClassProfile w' s ∘ σ = placeClassProfile w s := by unfold placeClassProfile; rw [← o.base]; rfl
  have left := isValid_and_hasSomeNorm_of_mem_raw sound' s c'; have right := isValid_and_hasSomeNorm_of_mem_raw sound s c
  rw [← e, ← eV] at right ⊢
  rw [← o.spare_eq]
  exact ⟨c', by simp, exact_pull (fun x m => ⟨(left x m).1, (left x m).2.1, (right _ (List.mem_map_of_mem m)).2.1⟩) (band_mem_div w' s)
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 (left · · |>.2.2), fun υ m => unit_of_mem υ (List.mem_append_right _ m)⟩) X' X⟩

set_option maxHeartbeats 1600000 in
theorem eventually_on {U M : P' → ℝ} {p : (P' → ℝ) → ℝ → Prop} (cU : IsConvex U) (cM : IsConvex M) (M0 : 0 ≤ M) (h : ∀ᶠ S in scales X' (pencils w'), IsConvex (S.U.1 - U) →
    IsSaturatedBaseScale w' s S → ∀ (c : Pick w') ⦃W a⦄, p W a → S.fits.family.HasDeepNormOnLayer (test w' s (raw s c.k) (spare w' s) S) (fun _ => {M}) W a) (c : Pick w) :
    ∀ᶠ S in scales X (pencils w), S.l.IsCountablyGenerated → ∀ ⦃b⦄ (f : S.Fits b), ∃ A > 0, ∃ n > (0 : ℕ), ∀ ⦃W a⦄, p W a → 0 ≤ a → W ∘ σ ∈ S.base →
      f.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s).tail S) (fun _ => {(n : ℝ)⁻¹ • M ∘ σ}) (W ∘ σ) (A * a) := by
  obtain ⟨⟨c', len, same⟩, ⟨hom⟩, U₁, c₁, B₁, m₁, heavy⟩ := And.intro (o.exists_pick sound sound' s c) (And.intro o.lifting.hom (exists_weight_bound₂ sound' s))
  obtain ⟨base, plus, B, mB, sub, all⟩ := exists_scales ((w'.grid.segment w'.i).1.trans (Basic.le_pencils w' w'.i)) h
  have low := add_mem mB m₁
  have deg {u : P' → ℝ} (c : IsConvex u) := polars_mem (Tests.Space.mem_div (Y := convex P') c)
  obtain ⟨H, big, all, same, mU, mU₁, mem, maj⟩ := exists_big_polar X' (all.and (same.and ((deg cU).and ((deg c₁).and ((deg low.1).and (deg Divisors.majorant_mem))))))
  have am := ample_polar (H := H) X'.self
  obtain ⟨R, (R0 : 0 < R), ⟨-, first⟩, -, second⟩ := ((eventually_gt_atTop 0).and ((am.eventually ⟨_, mU⟩).and (am.eventually ⟨_, mU₁⟩))).exists
  filter_upwards [scales_polars same, scales_convex (o.lifting.pulls H.2), scales_convex (o.lifting.pulls cM), scales_base (u := (B + B₁) ∘ σ) (.of_mem ⟨o.lifting.pulls low.1,
    (low.2.1 <| σ ·), low.2.2.imp fun _ k => ⟨k.1, (k.2.pull hom).mono fun q => sub_le_sub_right (mul_le_mul_of_nonneg_left (o.le q) k.1) _⟩⟩)] with S same mH mM mB count b f
  let S' : Scale X' :=
    { I := S.I, l := S.l, N := S.N, pos := S.pos, lim := S.lim, H, U := ⟨_, (big.smul R0).1⟩, B := ⟨_, low.1⟩, large := big, big := big.smul R0
      maj := deg_le (H := H) ((Submodule.smul_mem_iff _ R0.ne').1 ((convex P').polar ⟨_, (big.smul R0).1⟩).2) maj
      deg := (Deg H).smul_mem R (Tests.Space.polar H).2, ample := ⟨R, R0, by simp⟩, mem, nonneg := low.2.1, base, posPart := plus _
      sub m := (sub _ m).imp fun _ k => ⟨k.1, k.2.mono ((m₁.1.const_mul k.1.le).congr fun _ => by dsimp; ring)⟩ }
  replace all := all S' rfl rfl first (heavy count low second (IsConvex.congr ‹B ∈ X'.lows _›.1 fun _ => (add_sub_cancel_right ..).symm)) c'
  obtain ⟨⟨κ, κ0, under⟩, t, -, -, wide⟩ := And.intro f.ge (S.sub mB)
  obtain ⟨K, one, long, -, round⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (t / κ)).and (eventually_dominates S ((Deg S.H).smul_mem R mH)))).exists
  obtain ⟨A, (frames : Transport.HasFrames d K A)⟩ := (Transport.Frame.exists_rounds d K).exists
  have K0 := one_pos.trans_le one; have A0 := one_pos.trans_le frames.1; have := Transport.cost_twist_constant_pos d K; have := Transport.cost_twist_constant_pos d d'
  obtain ⟨θ, θ0, θ₁, θ₂⟩ := ((eventually_le_nhds (inv_pos.2 A0)).and (eventually_le_nhds (mul_pos (slight_pos d) K0))).exists_gt
  obtain ⟨n, n0, thin⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const θ0).eventually (eventually_dominates S mM))).exists
  replace thin := unscaledFamily_dom (u := (n : ℝ)⁻¹ • M ∘ σ) f θ0.le (by simpa [smul_smul, n0.ne'] using thin.smul (abs_of_nonneg (inv_nonneg.2 n.cast_nonneg)).le)
  refine ⟨A * Transport.cost d K * ((d' + 1) * Transport.cost d d'), by positivity, n, n0, fun W a on a0 mW => ?_⟩
  obtain ⟨x, x0, deep⟩ := all on
  obtain ⟨y, ⟨y0, dom⟩, -, le⟩ := ((Family.eventually_dom (F := f.family) (S.posPart mW) θ0).and (Ioc_mem_nhdsGT x0)).exists
  have small {r} (l : θ ≤ r) (i) : Transport.AreSmall X.self (f.family.add (y • (W ∘ σ)⁺) (fun _ => {(n : ℝ)⁻¹ • M ∘ σ}) i) (r • f.family.h i) := by
    rintro _ (rfl | rfl)
    exacts [⟨smul_nonneg (S.pos i).le (smul_nonneg y0.le (posPart_nonneg _)), _, rfl, (dom.mono l).dom i⟩,
      ⟨smul_nonneg (by positivity) (M0 <| σ ·), (thin.mono l).deg i, one_smul .., (thin.mono l).dom i⟩]
  rw [mul_assoc (A * _)]
  refine ⟨y, y0, deep_shorter (Prime.deep_of_modulus (l := S.l) (.of_forall fun i => ((f.family.ample i).smul K0).nef) (by positivity) fun ω lim ε pos => ?_) one frames f.family.big
    f.family.ample (small θ₁) (by positivity)⟩
  filter_upwards [le_of_deep (l := S.l) deep (tendsto_pushed lim d' d) (show 0 < ε / ((d' + 1) * Transport.cost d d') by positivity)] with i k Y E m fine mod
  have more : IsConvex ((K • f.family.h i).1 - (S'.fits.family.h i).1 ∘ σ) := (IsConvex.add round ((((IsConvex.const_mul under K0.le).add wide).add
    (IsConvex.const_mul S.B.2 (sub_nonneg.2 ((div_le_iff₀ κ0).1 long)))).const_mul (S.pos i).le)).congr fun _ => by dsimp [S']; ring
  obtain ⟨F, rows, good, few, tame⟩ := exists_image (fine_larger (D' := (· ∘ σ) '' S'.fits.family.add (x • W⁺) (fun _ => {M}) i) fine S.large ((f.family.ample i).smul K0)
    (by rw [smul_smul]; exact small θ₂ i) (by
      rintro _ ⟨_, rfl | rfl, rfl⟩
      exacts [⟨_, .inl rfl, smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_right le (posPart_nonneg (W ∘ σ))) (S.pos i).le⟩,
        ⟨_, .inr rfl, fun q => mul_le_of_le_one_left (M0 _) n.cast_inv_le_one⟩])) mod lim hom mH (S'.fits.family.ample i) more
  replace good := good more fun _ => Set.mem_image_of_mem _
  refine le_of_eq_of_le (congrArg abs (congrArg₂ (S.N i ^ · * ·) len (same _ (fun _ => rfl) F E good.thick fine.thick rows)).symm) ((k good tame).trans ?_)
  exact add_le_add ((mul_le_mul_of_nonneg_left few a0).trans_eq (by ring)) (le_of_eq (by field_simp))

end Omits
end FormsAsCovers.Summit.Far.Short
