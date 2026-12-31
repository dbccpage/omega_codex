import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Basic

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Joint
open Filter Set Main Transport Layers Layers.Family
open Real (exp exp_pos)
open Fibres (FactorWithLines strict lineTest lifts hilbertTest)
open _root_.FormsAsCovers.Summit.Boundary (Scale scales scales_base scales_deg scales_polars)
open _root_.FormsAsCovers.Summit.Near (lifted)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X}

namespace Lines

variable (d) in
theorem exists_deep : ∃ c ≥ (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃V R : P → ℝ⦄ ⦃k : List (Exact.Class P × (P → ℝ))⦄ ⦃l L D⦄ ⦃a b : ℝ⦄
    ⦃K : ℕ⦄, letI t : F.Tests := fun i => F.N i ^ (l.length + k.length) • Far.Prime.exact d V k l (F.H i)
    k.map (·.2) ++ l = L → F.Small D → ends L ∈ F.base → 0 < K → R ∈ F.base → 0 ≤ R → F.Dom (tiny d / 2) (strict R L) → F.Dom (tiny d / 2) ((K : ℝ) • R) →
      0 ≤ a → 0 ≤ b → F.HasDeepNormOnLayer t D (strict R L) a → F.HasDeepNormOnLayer t D (strict R L ⊓ ends L) b →
        F.Deep (fun i => ((K : ℝ) * F.N i ^ (k.length + l.length + 1)) • lineTest V R d (F.H i) k l) D (c * (a + K * b)) := by
  refine (exists_far d).imp fun c => .imp_right fun far P _ X F V R k l L D a b K same s base K0 mem R0 dR dK a0 b0 bound wall => ?_
  have eq := strict_eq R0 L
  have mR : strict R L ∈ F.base := eq ▸ F.posPart (sub_mem mem base)
  refine imp (far s K0 mR mem (Fibres.strict_mem R0 _) dR dK a0 b0 bound (s.on wall (inf_mem mR (sub_mem mem mR)) 1 ?_)) le_rfl fun i Y E f => ⟨f, ?_⟩
  · rw [one_smul]; exact posPart_mono (inf_le_inf_left _ (sub_le_comm.1 (eq ▸ le_posPart _)))
  have one := value_times (F := F) (t := fun i => F.N i ^ (l.length + k.length) • Far.Prime.exact d V k l (F.H i)) (dR.smul (inv_pos.2 (F.pos i)).le)
    (dR.smul (inv_pos.2 (F.pos i)).le) (F.N i - 1) E
  rw [sub_smul, one_smul, sub_add_cancel, smul_inv_smul₀ (F.pos i).ne', sub_one_mul, sub_add_cancel] at one
  have comm : lifts V d (F.H i) k ∈ steady (F.H i) := list_prod_mem (List.forall_mem_map.2 fun _ _ => lifted_mem _)
  change _ = (K : ℝ) * value _ E
  rw [one]
  change _ = _ * (_ * (F.N i ^ (l.length + k.length) * Far.Prime.exact d V k l (F.H i) (Fibres.derive _ _ _ _)))
  rw [smul_inv_smul₀ (F.pos i).ne']
  have swap θ f : lifts V d (F.H i) k (Fibres.derive _ (Tests.Cox.const d 0) θ f) = Fibres.derive _ (Tests.Cox.const d 0) θ (lifts V d _ k f) :=
    (LinearMap.congr_fun (comm _ ⟨_, rfl⟩) f).symm
  simp [value, lineTest, Far.Prime.exact, swap, same]; ring

theorem expand {A ι : Type} [Ring A] [Algebra ℝ A] {f : ι → A} {g : ι × Bool → A} {p : A → ℝ → Prop} {a : ℝ} (l : List ι)
    (mix : ∀ i, ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ f i = x • g (i, true) + y • g (i, false))
    (linear : ∀ ⦃Φ Ψ a⦄ ⦃x y : ℝ⦄, |x| ≤ 1 → |y| ≤ 1 → p Φ a → p Ψ a → p (x • Φ + y • Ψ) (2 * a)) (all : ∀ k : List (ι × Bool), k.map Prod.fst = l → p (k.map g).prod a) :
    p (l.map f).prod (2 ^ l.length * a) := by
  induction l generalizing p with
  | nil => simpa using all [] rfl
  | cons i l old =>
    obtain ⟨x, y, hx, hy, eq⟩ := mix i
    have each (b) : p (g (i, b) * (l.map f).prod) (2 ^ l.length * a) := old (p := fun Φ => p (g (i, b) * Φ))
      (fun _ _ _ _ _ hx hy h k => by simpa [mul_add] using linear hx hy h k) fun k e => by simpa using all ((i, b) :: k) (by simp [e])
    simpa [eq, add_mul, pow_succ', mul_assoc] using linear hx hy (each true) (each false)

theorem lifted_linear (H : (convex P).Convex) (x y : ℝ) (ζ ξ : Exact.Class P) (D : P → ℝ) :
    lifted (hilbertTest H d (x • ζ + y • ξ) D) = x • lifted (hilbertTest H d ζ D) + y • lifted (hilbertTest H d ξ D) := by
  refine LinearMap.ext fun f => funext fun g => ?_
  change Fibres.exists_linearLimit.choose _ = x • Fibres.exists_linearLimit.choose _ + y • Fibres.exists_linearLimit.choose _
  rw [← Fibres.exists_linearLimit.choose.map_smul, ← Fibres.exists_linearLimit.choose.map_smul, ← map_add]
  exact congrArg _ (funext fun j => by simp [Exact.Class.add_poly, Exact.Class.smul_poly])

theorem classes_eq (s) : (C.bandData.plan w.σ w.l w.spare).classes s = w.l.map fun x => ((C.bandData.ζ x.2 s).pull fun q => (x.1 q).1, exp s • fun q => (x.1 q).2) :=
  List.map_map ..

theorem bound_classes_of_bound_raw_classes {s a : ℝ} {S : Scale X} {l D W} (s0 : 0 ≤ s) (a0 : 0 ≤ a) (small : S.fits.family.Small D) (mem : W ∈ S.base)
    (all : ∀ k, k.map Prod.fst = w.l → S.fits.family.HasDeepNormOnLayer (test w s (raw s k) l S) D W a) :
    S.fits.family.HasDeepNormOnLayer (test w s ((C.bandData.plan w.σ w.l w.spare).classes s) l S) D W (2 ^ w.l.length * a) := by
  obtain ⟨T, linear, eq⟩ : ∃ T : DegreeFunctionEnd S.H → S.fits.family.Tests, (∀ (x y : ℝ) Φ Ψ, T (x • Φ + y • Ψ) = x • T Φ + y • T Ψ) ∧
      ∀ k, k.length = w.l.length → test w s k l S = T (lifts (placeClassProfile w s) d S.H k) := by
    refine ⟨fun Φ i => S.N i ^ (l.length + w.l.length) • (.proj 0 ∘ₗ Fibres.derive S.H (Tests.Cox.const d 0) (Fibres.points l) ∘ₗ Φ),
      fun x y Φ Ψ => funext fun i => LinearMap.ext fun f => ?_, fun k e => by rw [← e]; rfl⟩
    simp; ring
  rw [eq _ (by simp [classes_eq]), classes_eq, lifts, List.map_map]
  refine (expand (p := fun Φ a => 0 ≤ a ∧ S.fits.family.HasDeepNormOnLayer (T Φ) D W a) (g := fun x => lifted (hilbertTest S.H d
    ((C.classes.far.ζ x.2).pull fun q => (place s x.1.1 q).1) (Exact.point (placeClassProfile w s) (exp s • fun q => (x.1.1 q).2)))) w.l (fun i => ?_)
    (fun Φ Ψ a x y hx hy h k => ⟨mul_nonneg zero_le_two h.1, ?_⟩) fun k e => ⟨a0, ?_⟩).2
  · obtain ⟨x, y, le, mix⟩ := C.classes.mix i.2 s
    have rank : (3 : ℝ) ≤ frank G.n := mod_cast G.rank
    replace le := max_le_iff.1 (le.trans (Real.exp_le_one_iff.2 (by nlinarith only [rank, s0])))
    refine ⟨x, y, le.1, le.2, ?_⟩
    dsimp only [Function.comp]
    rw [← lifted_linear, show C.bandData.ζ i.2 s = _ from mix]
    simp only [Exact.Class.pull_add, Exact.Class.pull_smul, Exact.Class.pull_pull]; rfl
  · have less {t} {x : ℝ} (l : |x| ≤ 1) (k : S.fits.family.HasDeepNormOnLayer t D W a) : S.fits.family.HasDeepNormOnLayer (x • t) D W a :=
      k.imp fun _ => .imp_right fun k => mono (smul k x) (mul_le_of_le_one_left h.1 l)
    rw [linear, two_mul]; exact (less hx h.2).add (less hy k.2) small mem
  have := all k e
  rwa [eq _ (by simp [raw, ← e]), raw, lifts, List.map_map] at this

theorem leak_eventually_mul_exp_neg_depth_le (a b : ℝ) (m n : ℕ) : ∀ᶠ s : ℝ in atTop, a * ((b * exp (s ^ 2) ^ m / 1) ^ n * exp (-(depth s : ℝ) / 4)) ≤ exp (-(2 * s)) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (192 * (n * m + 4) : ℝ), Real.tendsto_exp_atTop.eventually_ge_atTop (a * b ^ n)] with s one large le
  have cube := Real.pow_div_factorial_le_exp (s / 2) (by positivity) 3
  have floor : exp (s / 2) < depth s + 1 := Nat.lt_floor_add_one _
  norm_num [Nat.factorial] at cube
  grw [div_one, mul_pow, ← mul_assoc, ← mul_assoc, le, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith only [cube, floor, one, mul_le_mul_of_nonneg_right large (sq_nonneg s)])

omit [NeZero d] in
theorem eventually_fst_of_eventually_atTop {p : ℝ → Prop} (h : ∀ᶠ s in atTop, p s) : ∀ᶠ x in heavy w, p x.1 :=
  (eventually_scaleFilter_iff w).2 ⟨0, .zero, h.ratCast_atTop.mono fun _ h => .of_forall fun _ _ _ => h⟩

variable (w) in
theorem eventually_family_small_majorant : ∀ᶠ x in heavy w, x.2.fits.family.Small fun _ => {majorant} := by
  have s0 := slight_pos d
  have c : majorant ∈ (convex P).Convex := Divisors.majorant_mem
  refine (eventually_scaleFilter_iff w).2 ⟨(slight d)⁻¹ • majorant, Divisors.smul_mem (inv_pos.2 s0).le c, .of_forall fun s =>
    (scales_deg (Tests.Space.mem_div (Y := convex P) c)).mono fun S mem large _ i => ?_⟩
  have dom : (convex P).Dominates (slight d • (S.U.1 + S.N i • S.B.1)) majorant := .mono (H := majorant) ⟨add_mem c c, (sub_self (majorant (P := P))).symm ▸ zero_mem _⟩ <| by
    convert (convex P).Convex.smul_mem s0.le ((convex P).Convex.add_mem large ((convex P).Convex.smul_mem (S.pos i).le S.B.2)) using 1
    match_scalars <;> field_simp
  rintro _ rfl
  exact ⟨fun p => (Divisors.majorant_pos p).le, ⟨majorant, mem⟩, rfl, dom.1, dom.2⟩

variable (sound : IsSound w)
include sound

theorem eventually_base_estimate : ∀ᶠ x in heavy w, letI s : ℝ := x.1; letI L := units w s (spare w s)
    (∀ υ ∈ L, υ ∈ x.2.base) ∧ ends L ∈ x.2.base ∧ core w s (spare w s) (depth s) ∈ x.2.base := by
  have fast : X.IsLow (pencils w) (C.fast ∘ w.σ) := .of_mem ⟨w.grid.first.convex, w.grid.first.1, 1, zero_le_one, .of_nonneg (by
    rw [one_smul, pencils, add_sub_cancel_left]; exact Finset.sum_nonneg fun j _ => (w.grid.segment j).1)⟩
  refine (eventually_scaleFilter_iff w).2 ⟨0, .zero, .of_forall fun s => ?_⟩
  filter_upwards [scales_base fast, scales_base (sound.base s C.classes.outer.base C.classes.outer.concave),
    (List.finite_toSet _).eventually_all.2 fun υ m => scales_base (sound.line s υ m)] with S fast (mem : -placeClassProfile w s ∈ S.base) lines _ _
  have sum : ends (units w s (spare w s)) ∈ S.base := list_sum_mem (List.forall_mem_map.2 fun υ m => S.posPart (lines υ m))
  exact ⟨lines, sum, sub_mem (sub_mem (neg_mem_iff.1 mem) sum) (nsmul_mem fast _)⟩

set_option maxHeartbeats 800000 in
theorem eventually_raw_tests_small_on_walls : ∀ᶠ x in heavy w, letI s : ℝ := x.1; ∀ k, k.map Prod.fst = w.l →
    x.2.fits.family.HasDeepNormOnLayer (test w s (raw s k) (spare w s) x.2) (fun _ => ∅) (core w s (spare w s) (depth s) ⊓ ends (units w s (spare w s))) (exp (-(2 * s))) := by
  obtain ⟨B, B0, tests, factors⟩ := ((eventually_ge_atTop 0).and ((eventually_exact d).and sound.eventually_factor)).exists
  refine (eventually_base_estimate sound).mp ((eventually_scaleFilter_iff w).2 ⟨0, .zero, ?_⟩)
  filter_upwards [Eventually.ratCast_atTop ((eventually_ge_atTop (0 : ℝ)).and
    (leak_eventually_mul_exp_neg_depth_le (singleCutConstant d ^ (w.spare.length + w.l.length)) B (frank G.n - 1 + 1) (w.spare.length + w.l.length + 1)))] with s ⟨s0, tiny⟩
  generalize (s : ℝ) = s at s0 tiny ⊢
  have count : {k : List (_ × Bool) | k.map Prod.fst = w.l}.Countable := by
    refine (countable_range fun b : List Bool => w.l.zip b).mono fun k e => ?_
    exact mem_range.2 ⟨k.map Prod.snd, (List.zip_of_prod e rfl).symm⟩
  choose f same each using factors s
  filter_upwards [(eventually_countable_ball count).2 fun k e => scales_polars (X := X) (Z := pencils w) (tests (f k e) (l := spare w s)
    (List.forall_mem_map.2 fun υ m => Submodule.smul_mem _ _ (w.factors.unit υ m)) (exp (s ^ 2)) (Real.one_le_exp (sq_nonneg s)) 1 ⟨one_pos, le_rfl⟩)]
    with S tests _ big ⟨base, _, mem⟩ k e
  replace tests := tests k e (F := S.fits.family) ⟨S.lim, fun _ => (Tests.Space.polar S.H).2⟩
  specialize same k e; specialize each k e
  generalize f k e = f at tests same each
  have len : f.length = w.l.length := by simpa [raw, ← e] using congrArg List.length same
  have eq : lines f (spare w s) = units w s (spare w s) := by simpa [units, raw, ← e, Function.comp_def] using congrArg (List.map Prod.snd) same
  have thin : Exact.thin (P := Exact.Positions C.T.P C.k) 1 = id := funext fun _ => by simp [Exact.thin]
  have more {u} (c : IsConvex (S.B.1 - u)) (i) : S.U.1 + S.N i • S.B.1 - S.N i • u ∈ (convex P).Convex := by
    rw [add_sub_assoc, ← smul_sub]; exact add_mem S.U.2 ((convex P).Convex.smul_mem (S.pos i).le c)
  have fits : S.fits.family.Fits f (spare w s) (exp (s ^ 2)) 1 1 := by
    refine ⟨⟨one_pos, le_rfl⟩, fun y m i => ?_, fun υ m i => ?_⟩
    · obtain ⟨x, m, eq⟩ := (each y m).2
      rw [(eq 1).1, (eq 1).2, thin, Function.id_comp, one_mul, one_mul]
      refine ⟨?_, more (big.factor x m).2 i⟩
      change exp (s ^ 2) • (S.U.1 + S.N i • S.B.1) - _ ∈ (convex P).Convex
      rw [smul_add, add_sub_right_comm]
      exact (convex P).Convex.add_mem (big.factor x m).1 ((convex P).Convex.smul_mem (exp_pos _).le ((convex P).Convex.smul_mem (S.pos i).le S.B.2))
    have unit : υ ∈ Grand.Limit.units P := (List.mem_append.1 m).elim (List.forall_mem_map.2 (fun y _ => y.unit) υ)
      (List.forall_mem_map.2 (fun υ m => Submodule.smul_mem _ _ (w.factors.unit υ m)) υ)
    rw [inv_one, one_smul]
    exact ⟨(convex P).Convex.add_mem ((convex P).Convex.add_mem S.U.2 ((convex P).Convex.smul_mem (S.pos i).le S.B.2))
      ((convex P).Convex.smul_mem (S.pos i).le ((convex P).sup_mem (Divisors.unit_mem unit) (zero_mem _))), more (big.line υ (eq ▸ m)) i⟩
  have wall := (tests.walls (D := fun _ => ∅) (j := depth s) fits (fun _ _ m => m.elim) (eq ▸ base) B0 (exp_pos _).le (Nat.floor_pos.2 (Real.one_le_exp (by positivity))) mem
    fun q _ => by
      have pos : 0 ≤ ends (units w s (spare w s)) q ∧ 0 ≤ depth s * (C.fast ∘ w.σ) q := ⟨ends_nonneg _ q, mul_nonneg (Nat.cast_nonneg _) (w.grid.first.1 q)⟩
      rw [eq, show core w s (spare w s) (depth s) q = placeClassProfile w s q - ends (units w s (spare w s)) q - depth s * (C.fast ∘ w.σ) q by simp [core]]
      refine ⟨by linarith only [pos], by linarith only [pos], fun u m => ?_⟩
      have : u q ≤ ends _ q := (le_posPart u).trans (List.single_le_sum (List.forall_mem_map.2 fun _ _ => posPart_nonneg _) _ (List.mem_map_of_mem m)) q
      linarith only [this, pos]).2
  have test : S.fits.family.exact f (spare w s) 1 = test w s (raw s k) (spare w s) S := funext fun i => by
    rw [exact_eq, ← same]; simp only [test, Far.Prime.exact, inv_one, one_smul, one_mul, List.length_map, pow_add]
  rw [test, eq] at wall
  exact wall.mono (by rwa [wallNormBoundLeak, len, spare, List.length_map])

omit sound [NeZero d] in
theorem strict_le {s : ℝ} {D} (m : D ∈ Icc 0 (C.bandData.V s ∘ w.σ)) (l) : strict D (units w s l) ≤ (core w s l (depth s))⁺ := fun p => by
  rw [strict_eq m.1]
  have le : D p ≤ max (min _ (2⁻¹ * placeClassProfile w s p) - exp (s / 2) * (C.pr (w.σ p)).chain.z) 0 := (m.2 p).trans_eq (congrFun (C.classes.rim s).1 (w.σ p))
  have pos : 0 ≤ ends (units w s l) p := ends_nonneg _ p
  have z := (C.pr (w.σ p)).chain.z_nonneg
  have floor : depth s ≤ exp (s / 2) := Nat.floor_le (exp_pos _).le
  change max (D p - ends _ p) 0 ≤ max (core w s l (depth s) p) 0
  rw [show core w s l (depth s) p = placeClassProfile w s p - ends (units w s l) p - depth s * (C.pr (w.σ p)).chain.z by simp [core, Infinity.Pole.legs_det]]
  grw [min_le_right] at le
  refine max_le ?_ (le_max_right ..)
  obtain h | h := le_or_gt (D p) 0
  · exact le_max_of_le_right (by linarith only [h, pos])
  exact le_max_of_le_left (by linarith only [h, (le_max_iff.1 le).resolve_right h.not_ge, mul_le_mul_of_nonneg_right floor z, mul_nonneg (exp_pos (s / 2)).le z])

end Lines

open Lines in
set_option maxHeartbeats 800000 in
theorem IsSound.hasLineBounds (sound : IsSound w) : HasFarBound w → HasBoundary w → HasLineBounds w := fun ⟨e, far⟩ ⟨b, b0, boundary⟩ => by
  obtain ⟨c, c0, deep⟩ := exists_deep d
  refine ⟨e + 1, ?_⟩
  filter_upwards [far, boundary, eventually_raw_tests_small_on_walls sound, eventually_base_estimate sound, eventually_family_small_majorant w, eventually_fst_of_eventually_atTop ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop (c * (1 + 2 ^ w.l.length))).and ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).eventually_ge_atTop
      (c * 2 ^ w.l.length * (b + 1)))))] with ⟨s, S⟩
  dsimp only [Function.comp_apply, id]; generalize (s : ℝ) = s
  intro far boundary wall ⟨_, sum, mC⟩ small ⟨one, first, second⟩ D mem rim K K0 few dR dK
  have s0 : 0 ≤ s := by positivity
  have none : S.fits.family.Small fun _ => ∅ := fun _ _ m => m.elim
  have inf {u v} := inf_mem (F := S.fits.family) (u := u) (v := v)
  have mR : strict D (units w s (spare w s)) ∈ S.base := strict_eq rim.1 _ ▸ S.posPart (sub_mem mem sum)
  have le : (strict D (units w s (spare w s)))⁺ ≤ (core w s (spare w s) (depth s))⁺ := sup_le (strict_le rim _) (posPart_nonneg _)
  replace wall := bound_classes_of_bound_raw_classes s0 (exp_pos _).le none (inf mC sum) wall
  have main {E a} (small : S.fits.family.Small E) (a0 : 0 ≤ a)
      (on : S.fits.family.HasDeepNormOnLayer (test w s ((C.bandData.plan w.σ w.l w.spare).classes s) (spare w s) S) E (core w s (spare w s) (depth s)) a) :
      S.fits.family.Deep (fun i => ((K : ℝ) * S.N i ^ (w.l.length + w.spare.length + 1)) • lineTest (placeClassProfile w s) D d S.H ((C.bandData.plan w.σ w.l w.spare).classes s) (spare w s))
        E (c * (a + 2 ^ w.l.length * exp (-s))) := by
    have := deep (F := S.fits.family) (V := placeClassProfile w s) (k := (C.bandData.plan w.σ w.l w.spare).classes s) (l := spare w s) (b := 2 ^ w.l.length * exp (-(2 * s)))
      (by rw [classes_eq, List.map_map]; rfl) small sum K0 mem rim.1 dR dK a0 (by positivity) (small.on on mR 1 (by rwa [one_smul]))
      (small.on (wall.mono le_rfl fun _ => empty_subset _) (inf mR sum) 1 (by rw [one_smul, posPart_min, posPart_min]; exact inf_le_inf_right _ le))
    rw [show ((C.bandData.plan w.σ w.l w.spare).classes s).length = w.l.length by simp [classes_eq], show (spare w s).length = _ from List.length_map _] at this
    refine mono this (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) c0)
    grw [few, mul_left_comm, ← Real.exp_add]; exact le_of_eq (by ring_nf)
  refine ⟨mono (main none (by positivity) far) ?_, mono (main small (by positivity) (bound_classes_of_bound_raw_classes s0 (by positivity) small mC boundary)) ?_⟩
  · grw [(Real.exp_le_one_iff.2 (neg_nonpos.2 s0)).trans (one_le_pow₀ (n := e) one), pow_succ]
    linarith only [mul_le_mul_of_nonneg_left first (pow_nonneg s0 e)]
  rw [show -s / 2 = s / 2 + -s by ring, Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right second (exp_pos (-s)).le]

theorem eventuallyOnAllWings_hasLineBounds : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasFarBound w → HasBoundary w → HasLineBounds w :=
  Eventually.mono (eventuallyOnAllWings_isSound (G := G)) fun _ h _ => ⟨fun a => (h.1 a).hasLineBounds, fun a => (h.2 a).hasLineBounds⟩

end FormsAsCovers.Summit.Joint
