import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.FinitelyManyFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequencesToScales

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Layers.Family (singleCutConstant one_le_singleCutConstant)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X}
  {s A a : ℝ} {mid : P → P} {U : P → ℝ} {D : Set (P → ℝ)}

variable (G) in
def normAt (B s : ℝ) : ℝ := (2 * exp (s ^ 2)) ^ (frank G.n - 1 + 1) * B

variable (G) in
theorem one_le_normAt {B : ℝ} (one : 1 ≤ B) (s) : 1 ≤ normAt G B s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Real.one_le_exp (sq_nonneg s)])) one

variable (w) in
def depthError (K : ℝ) (l : ℕ) : ℝ := (count w + K) * (2 * K) ^ count w * (2 * exp (-l / 4))

omit [NeZero d] in
variable (w) in
theorem error_pos_of_one_le {K : ℝ} (one : 1 ≤ K) (l) : 0 < depthError w K l := by unfold depthError; positivity

variable (w) in
def AtDepth (U : P → ℝ) (j : ℕ) (B A s : ℝ) (D : Set (P → ℝ)) (Z : P → ℝ) (a : ℝ) : Prop := ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S →
  ∀ (c : Pick w) (l : ℕ), 4 ≤ l ∧ normAt G B s * (2 * exp (-l / 4)) ≤ 1 →
    S.fits.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s) S) (fun _ => D) (core w s (spare w s) (l + j) ⊓ Z) (A * (a + depthError w (normAt G B s) l))

variable (w s) in
structure Stocks (S : Scale X) : Prop where
  fast : C.fast ∘ w.σ ∈ S.base
  band : placeClassProfile w s ∈ S.base
  lines : ∀ υ ∈ units w s (spare w s), υ ∈ S.base
  fibres (M) : fibres w M ∈ S.base
  prime (m) : (fun q => (C.pr (w.σ q)).det.zp m) ∈ S.base

theorem eventually_stocks (sound : IsSound w) (s) : ∀ᶠ S in scales X (pencils w), Stocks w s S := by
  filter_upwards [scales_base (Five.isLow_leg sound.unit).1, scales_base (isLow_pencils_band sound s), (List.finite_toSet _).eventually_all.2 fun υ m => scales_base (sound.line s υ m),
    eventually_countable_forall.2 fun M => scales_base (Five.isLow_fibres sound M), eventually_countable_forall.2 fun m => scales_base ((Five.isLow_leg sound.unit).2 m)] with S
    using Stocks.mk

omit [NeZero d] in
theorem Stocks.core {S : Scale X} (h : Stocks w s S) {l} (sub : l ⊆ spare w s) (j) : core w s l j ∈ S.base := sub_mem (sub_mem h.band
  (list_sum_mem (List.forall_mem_map.2 fun υ m => S.posPart (h.lines υ (List.mem_append.2 ((List.mem_append.1 m).imp_right (sub ·))))))) (nsmul_mem h.fast _)

omit [NeZero d] in
theorem core_apply (l j q) : core w s l j q = placeClassProfile w s q - ends (units w s l) q - j * C.fast (w.σ q) := by simp [core]

theorem Stocks.fits {S : Scale X} (stocks : Stocks w s S) (middle : IsMiddle w mid) (A1 : 1 ≤ A) {ρ : Rig w s} (ma : ρ.b.a ∈ S.base) (c : Pick w) (heavy : IsSaturatedBaseScale w s S) (h : ρ.Fits mid A S) :
    ρ.b.Fits (ρ.lineTestList c) S.fits.family (count w : ℝ)⁻¹ := by
  obtain ⟨t, under⟩ := h
  have N1 : (1 : ℝ) ≤ count w := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨by positivity, (S.lim.eventually_ge_atTop t).mono fun i big => ?_, ma, ρ.eq.2.1 ▸ stocks.band, fun x m => stocks.lines _ (ρ.mem_units m)⟩
  have p := S.pos i
  exact ⟨(((under.add (IsConvex.const_mul S.B.2 (sub_nonneg.2 big))).add (ρ.b.convex.1.const_mul (sub_nonneg.2 A1))).add
    ((middle.pulls ρ.b.convex.1).const_mul (zero_le_one.trans A1))).congr fun _ => by dsimp; ring,
    (((ρ.under heavy).const_mul (c := (count w : ℝ)⁻¹ * S.N i) (by positivity)).add S.U.2).congr fun _ => by dsimp; field_simp; ring⟩

theorem Site.isTrue (sound : IsSound w) (ρ : Rig w s) (x : Site C.classes) : ∃ a b, ρ.IsTrue (.finite (x.core ∘ foot w s) a b) := by
  refine ⟨Scales.concave_inf ?_ (.of_unit (neg_mem (base_unit sound s _).1)), fun q pos => ⟨?_, ?_⟩, .prime x _ _⟩
  · exact ((ρ.eq.2.1 ▸ ρ.b.concave).add (Divisors.sup_mem (Divisors.unit_mem (Submodule.smul_mem _ (x.ε : ℝ) (base_unit sound s (Boxes.margin _ x.m)).1)) IsConvex.zero)).congr
      fun _ => (neg_add_eq_sub ..).trans (neg_sub ..).symm
  · exact (congrFun ρ.fibre q).trans ((Infinity.Pole.legs_det _).1.symm.trans (((Boxes.legOver_spec x.v).1 (Graph.Pair.det_fixed _)).symm.trans
      (negPart_eq_zero.2 (lt_min_iff.1 pos).2.le)))
  rw [ρ.eq.2.1]; exact min_le_of_left_le (sub_le_self _ (le_max_right ..))

set_option maxHeartbeats 800000 in
theorem OnPoints.prime (h : OnPoints w s mid U A D 0) (sound : IsSound w) (middle : IsMiddle w mid) (A1 : 1 ≤ A) (ρ : Rig w s) (c : Pick w) {p : ℕ} (prime : p.Prime) :
    ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → S.fits.family.Small (fun _ => D) → ρ.Fits mid A S → Stocks w s S →
      ∀ j, S.fits.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s) S) (fun _ => D) (core w s (spare w s) j ⊓ fun q => (C.pr (w.σ q)).det.zp p) 0 := by
  have m0 := mul_ne_zero prime.ne_zero (goodPrime C.classes).prime.ne_zero; have B1 := ρ.b.one_le
  obtain ⟨𝒱, k, divides, cover⟩ := Boxes.exists_primePoints (V := C.classes.V) (C.T.moved C.k · |>.det_fixed) m0
  let x (n : ℕ) (v : 𝒱) : Site C.classes := ⟨_, v, 1 / (n + 1), m0, Bool.forall_bool.2 ⟨by
    simpa using! (NumberField.FinitePlace.norm_lt_one_iff_mem (Grand.Fld G.n) _ _).2 ((goodPrime C.classes).v.asIdeal.mul_mem_left p (goodPrime C.classes).mem), divides _ v.2⟩, by positivity⟩
  filter_upwards [eventually_countable_forall.2 fun n => eventually_all.2 fun v => (h ρ c ((x n v).isTrue sound ρ).choose_spec.choose_spec).and
    ((scales_base (base_unit sound s (((x n v).ε : ℝ) • Boxes.margin _ (x n v).m)).2).and (scales_base (base_unit sound s (Boxes.legOver v.1).val).2)),
    scales_base ρ.low, scales_base (base_unit sound s (Boxes.margin _ (p * (goodPrime C.classes).p))).2, scales_polars (Scales.eventually_family (k := ρ.lineTestList c) (t := Scales.global (ρ.lineTestList c))
      ((Scales.eventually_norm (k := ρ.lineTestList c) (Z := fun _ => ρ.b.Z) ρ.b.convex.1 (zero_le_one.trans B1) fun x _ => ⟨ρ.b.convex.2, x.exact⟩).mono
        fun _ h _ _ _ _ _ _ _ _ _ am u thick on N one z => h am u thick on N one fun _ _ => z))] with S each ma mM crude fixed heavy small fits has j
  have mW := S.fits.family.inf_mem (has.core (fun _ => id) j) (has.prime p)
  have le q : core w s (spare w s) j q ≤ placeClassProfile w s q ∧ core w s (spare w s) j q ≤ Scales.strict (ρ.lineTestList c) 1 q := by
    have e := le_ends (l := units w s (spare w s)) q
    have top := (Scales.top_le (ρ.lineTestList c)).2 ⟨e.1, fun _ m => e.2 _ (ρ.mem_units m)⟩
    have z : 0 ≤ j * C.fast (w.σ q) := mul_nonneg j.cast_nonneg (Grand.Chain.z_nonneg _)
    exact ⟨by linarith only [core_apply (w := w) (s := s) (spare w s) j q, e.1, z], show _ ≤ ρ.b.V q - 1⁻¹ * _ by rw [ρ.eq.2.1, core_apply]; linarith only [top, z]⟩
  have low q : (core w s (spare w s) j ⊓ fun q => (C.pr (w.σ q)).det.zp p) q ≤
      max (min (placeClassProfile w s q) ((C.T.moved C.k (foot w s q)).det.anomaly (p * (goodPrime C.classes).p : ℕ))) 0 := by
    refine le_trans (min_le_min (le_max_of_le_left (le q).1) (le_of_le_of_eq ?_ (Grand.Chain.smul_fibreWeight ..).symm)) (max_min_distrib_right ..).ge
    obtain z | z := (C.pr (w.σ q)).det.z_nonneg.eq_or_lt'
    exacts [(le_add_of_nonneg_right (le_max_right ..)).trans (FormsAsCovers.Tube.zParameter_mul z m0).ge, (Grand.Chain.zp_eq_zero_of_z_pos _ z _).trans_le (le_max_right ..)]
  replace le q := (min_le_left _ ((C.pr (w.σ q)).det.zp p)).trans (le q).2
  change ∀ q, (core w s (spare w s) j ⊓ fun q => (C.pr (w.σ q)).det.zp p) q ≤ _ at le
  generalize core w s (spare w s) j ⊓ _ = W at mW le low ⊢
  simp only [ρ.test_eq c sound] at each ⊢
  refine (on_of_cover small le_rfl (by positivity) mW (S.posPart mM) (posPart_nonneg _) ((crude (F := S.fits.family) ⟨S.lim, fun _ => (Tests.Space.polar S.H).2⟩
    (has.fits middle A1 ma c heavy fits)).mono fun _ h _ _ thick => h thick fun _ => False.elim) fun ε ε0 => ?_).mono (mul_zero _).le
  obtain ⟨n, less⟩ := exists_nat_one_div_lt ε0
  refine ⟨𝒱.card, k + 1, fun i => if l : i < 𝒱.card then W ⊓ (x n (𝒱.equivFin.symm ⟨i, l⟩)).core ∘ foot w s else 0, fun i => ?_, fun q => ?_⟩
  · dsimp only; split_ifs with l
    swap; exact ⟨zero_mem _, Family.on_zero⟩
    generalize 𝒱.equivFin.symm _ = v
    obtain ⟨on, a, b⟩ := each n v
    simp only [map_smul] at a
    have m := S.fits.family.inf_mem mW (S.fits.family.inf_mem (sub_mem has.band (S.posPart a)) b)
    exact ⟨m, (on fixed heavy small fits _ m (posPart_mono (le_inf inf_le_right (inf_le_of_left_le le)))).mono (by simp [error])⟩
  rw [Finset.sum_range]
  simp only [Fin.is_lt, dite_true, Fin.eta, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rw [𝒱.equivFin.symm.sum_comp fun v => (W ⊓ (x n v).core ∘ foot w s)⁺ q]
  have M0 := posPart_nonneg ((C.T.moved C.k (foot w s q)).det.G (Boxes.margin _ (p * (goodPrime C.classes).p)))
  have sum : 0 ≤ ∑ v, (W ⊓ (x n v).core ∘ foot w s)⁺ q := Finset.sum_nonneg fun _ _ => le_max_right ..
  by_cases! all : ∀ v, (x n v).core (foot w s q) ≤ W q
  · refine (low q).trans (max_le ((cover ((1 / (n + 1) : ℚ) : ℝ) (by positivity) (foot w s q)).trans (add_le_add (le_trans (nsmul_le_nsmul_right ?_ k) (nsmul_le_nsmul_left sum k.le_succ))
      (mul_le_mul_of_nonneg_right (by simpa using less.le) M0))) (add_nonneg (nsmul_nonneg sum _) (mul_nonneg ε0.le M0)))
    rw [Finset.sum_apply, ← Finset.sum_coe_sort]; exact Finset.sum_le_sum fun v _ => max_le_max_right _ (le_min (all v) le_rfl)
  obtain ⟨v, lt⟩ := all
  exact le_add_of_le_of_nonneg (((le_max_of_le_left (le_min le_rfl lt.le)).trans (Finset.single_le_sum (f := fun v => (W ⊓ (x n v).core ∘ foot w s)⁺ q)
    (fun _ _ => le_max_right ..) (Finset.mem_univ v))).trans (le_self_nsmul sum k.succ_ne_zero)) (mul_nonneg ε0.le M0)

set_option maxHeartbeats 800000 in
theorem exists_infinity (sound : IsSound w) (middle : IsMiddle w mid) : ∃ j : ℕ, ∀ ⦃s U A D a⦄, OnPoints w s mid U A D a → 1 ≤ A → 0 ≤ a → ∀ (ρ : Rig w s) (c : Pick w) (l : ℕ),
    4 ≤ l ∧ ρ.b.B * (2 * exp (-l / 4)) ≤ 1 → ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → S.fits.family.Small (fun _ => D) → ρ.Fits mid A S →
      S.fits.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s) S) (fun _ => D) (core w s (spare w s) (l + j) ⊓ C.fast ∘ w.σ)
        (290 * price d ^ 5 * (A + 2 * count w ^ count w) * (a + depthError w ρ.b.B l)) := by
  let g := (lenses C.classes).g; let j := (lenses C.classes).j
  refine ⟨j, fun s U A D a h A1 a0 ρ c l ⟨deep, small⟩ => ?_⟩
  rw [two_mul] at small
  obtain ⟨B, site⟩ : ∃ B : Scales.Balls ρ.b.z ρ.b.V (fun p => max ((C.T.moved C.k (foot w s p)).det.G g) 0) ρ.b.graph (baseUnits w s) (exp (-l / 4)) l (l + j),
      ∀ i, ∃ k, letI A := ((lenses C.classes).balls l).ball k; (B.ball i).core = A.core ∘ foot w s ∧ (B.ball i).β = A.β := by
    rw [ρ.eq.2.1, ρ.eq.2.2, ρ.fibre]; exact ⟨((lenses C.classes).balls l).pull (foot w s), fun i => ⟨i, rfl, rfl⟩⟩
  have := B.countable
  have lU : ∀ u ∈ baseUnits w s, u ∈ Grand.Limit.units P ∧ X.IsLow (pencils w) u := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact base_unit sound s g
  have good (i) : ρ.b.Good (B.ball i).β _ l := ⟨(B.ball i).mem, (exp_pos _).le, deep, small⟩
  have holds (i) := ((B.ball i).holds fun u m => (lU u m).1).1
  have mem (i) : ∀ᶠ S in scales X (pencils w), (B.ball i).core ∈ S.base := let ⟨_, u, m, e⟩ := (B.ball i).shape _ (.head _)
    (eventually_all.2 fun n => scales_base (lU _ (m n)).2).mono fun S k => e ▸ S.fits.family.inf_mem (S.fits.family.inf_mem (S.fits.family.inf_mem (k 0) (k 1)) (k 2)) (k 3)
  filter_upwards [scales_base ρ.low, scales_base (lU _ ⟨_, ⟨g, rfl⟩, rfl⟩).2, eventually_stocks sound s, eventually_countable_forall.2 mem,
    eventually_countable_forall.2 fun i => h ρ c (.ball (B.ball i) (good i) (holds i) rfl _ (site i).choose_spec.1 (site i).choose_spec.2),
    scales_polars (B.eventually_on (fun u m => (lU u m).1) (fun _ => le_max_right ..) (exp_pos _).le deep small (ρ.lineTestList c)), scales_polars (eventually_countable_forall.2 fun i =>
      Scales.eventually_on (t := fun H => Scales.single (ρ.lineTestList c) H (B.ball i).β - Scales.global (ρ.lineTestList c) H) (Scales.eventually_inner (ρ.lineTestList c) (good i) (holds i)))]
    with S ma mM stocks mem ball on near fixed heavy sm ⟨t, under⟩
  have N1 : (1 : ℝ) ≤ count w := Nat.one_le_cast.2 (Nat.succ_pos _)
  have has : S.fits.family.Has S.H := ⟨S.lim, fun _ => (Tests.Space.polar S.H).2⟩
  have fits := stocks.fits middle A1 ma c heavy ⟨t, under⟩
  have mW := S.fits.family.inf_mem (stocks.core (fun _ => id) (l + j)) stocks.fast
  have e0 : 0 ≤ ρ.b.error (ρ.lineTestList c).length (exp (-l / 4)) l := by have := ρ.b.one_le; unfold Scales.Band.error; positivity
  simp only [ρ.test_eq c sound] at ball ⊢
  refine (on has fits sm mW (S.posPart mM) mem (fun q _ => ?_) (A * (a + ρ.b.error (ρ.lineTestList c).length (exp (-l / 4)) l) +
    ρ.b.error (ρ.lineTestList c).length (exp (-l / 4)) l / (count w : ℝ)⁻¹ ^ (ρ.lineTestList c).length) (by positivity) fun i => ?_).mono ?_
  · have z : 0 ≤ C.fast (w.σ q) := Grand.Chain.z_nonneg _
    have e := le_ends (l := units w s (spare w s)) q
    have := le_mul_of_one_le_left z (show (1 : ℝ) ≤ (l + j : ℕ) from Nat.one_le_cast.2 (by omega))
    have le : (core w s (spare w s) (l + j) ⊓ C.fast ∘ w.σ) q ≤ placeClassProfile w s q - ends (units w s (spare w s)) q - (l + j : ℕ) * C.fast (w.σ q) := inf_le_left.trans (by simp [core])
    simp only [ρ.eq.1, ρ.eq.2.1, Function.comp_apply]
    exact ⟨inf_le_right, by linarith [e.1], fun x m => by linarith [e.2 _ (ρ.mem_units m)]⟩
  · have m := S.fits.family.inf_mem mW (fits.inner (mem i))
    refine (congrArg (S.fits.family.HasDeepNormOnLayer · _ _ _) (funext fun n => ?_)).mp ((ball i fixed heavy sm ⟨t, under⟩ _ m
      (posPart_mono (inf_le_right.trans (le_inf inf_le_left le_rfl)))).add (near i has fits sm m (by simp)) sm m)
    dsimp only [Pi.add_apply]; module
  have := ρ.b.one_le; have := price_one_le_frameConstant d; have le := ρ.length_le c
  have less : ρ.b.error (ρ.lineTestList c).length (exp (-l / 4)) l ≤ depthError w ρ.b.B l := by rw [Scales.Band.error, ← two_mul, depthError]; gcongr; linarith
  have := error_pos_of_one_le w ρ.b.one_le l
  rw [inv_pow, div_inv_eq_mul, mul_assoc (290 * _)]
  grw [less, pow_le_pow_right₀ N1 le]
  exact mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg a0 (show (0 : ℝ) ≤ count w ^ count w by positivity)]) (by positivity)

variable (sound : IsSound w) (middle : IsMiddle w mid)
include sound middle

theorem exists_depth (A1 : 1 ≤ A) : ∃ j, ∃ B ≥ 1, ∃ A' > 0, ∀ ⦃s U D a⦄, OnPoints w s mid U A D a → 0 ≤ a →
    (∀ S : Scale X, IsConvex (S.U.1 - U) → S.fits.family.Small fun _ => D) → AtDepth w U j B A' s D (C.fast ∘ w.σ) a := by
  obtain ⟨⟨j, on⟩, B, one, rigs⟩ := And.intro (exists_infinity sound middle) (exists_countable_test_families sound middle A1)
  have := price_one_le_frameConstant d
  refine ⟨j, B, one, 290 * price d ^ 5 * (A + 2 * count w ^ count w), by positivity, fun s U D a h a0 small => ?_⟩
  obtain ⟨ρ, eq, fits⟩ := rigs s
  filter_upwards [fits, eventually_countable_forall.2 fun i : ℕ × Pick w × ℕ => eventually_imp_distrib_left.2 (on h A1 a0 (ρ i.1) i.2.1 i.2.2)] with S fits on fixed heavy c l
  obtain ⟨n, fits⟩ := fits heavy
  rw [normAt, ← eq n]
  exact (on (n, c, l) · fixed heavy (small S fixed) fits)

theorem HasPoints.infinite : HasPoints w mid → ∃ U, IsConvex U ∧ ∃ j, ∃ B ≥ 1, ∃ A > 0, ∃ e : ℕ, ∀ᶠ s : ℚ in atTop, AtDepth w U j B A s ∅ (C.fast ∘ w.σ) (s ^ e * primeClassSize w s)
  | ⟨U, cU, _, A1, _, e, h⟩ => let ⟨j, B, one, A, pos, k⟩ := exists_depth sound middle A1
    ⟨U, cU, j, B, one, A, pos, e, (h.and (eventually_ge_atTop 0)).mono fun s ⟨h, _⟩ => k h (by unfold primeClassSize; positivity) fun _ _ _ _ => False.elim⟩

theorem HasPoints.boundary (h : HasPoints w mid) : ∃ U, IsConvex U ∧ ∃ j, ∃ B ≥ 1, ∃ A > 0, ∀ (s : ℚ) M, AtDepth w U j B A s {majorant ∘ mid} (fibres w M) 0 := by
  obtain ⟨U, cU, A, A1, h, -⟩ := h
  obtain ⟨⟨j, B, one, A', pos, deep⟩, _, -, rigs⟩ := And.intro (exists_depth sound middle A1) (exists_countable_test_families sound middle A1)
  have s0 := slight_pos d; have := one_le_singleCutConstant (d := d)
  have cM : IsConvex (majorant ∘ mid) := middle.pulls Divisors.majorant_mem
  have more : IsConvex ((slight d)⁻¹ • majorant ∘ mid) := Divisors.smul_mem (inv_pos.2 s0).le cM
  have small (S : Scale X) (k : IsConvex (S.U.1 - (U + (slight d)⁻¹ • majorant ∘ mid))) : S.fits.family.Small fun _ => {majorant ∘ mid} := by
    simpa only [insert_empty_eq] using small_insert (D := fun _ => ∅) (M := majorant ∘ mid) (fun _ _ => False.elim) (fun q => (Divisors.majorant_pos (mid q)).le) <|
      unscaledFamily_dom S.fits s0.le <| Tests.Space.Dominates.mono (H := majorant ∘ mid) ⟨cM.add cM, sub_self (majorant ∘ mid) ▸ zero_mem _⟩ <|
        ((k.add cU).const_mul s0.le).congr fun _ => by dsimp; field_simp; ring
  refine ⟨_, Divisors.add_mem cU more, j, B, one, singleCutConstant d * A', by positivity, fun s M => ?_⟩
  replace h : OnPoints w s mid (U + (slight d)⁻¹ • majorant ∘ mid) A {majorant ∘ mid} 0 := fun ρ c _ x =>
    (h s ρ c x).mono fun _ h k => h ((k.add more).congr fun _ => by dsimp; ring)
  obtain ⟨ρ, -, fits⟩ := rigs s
  filter_upwards [deep h le_rfl small, fits, eventually_stocks sound s,
    eventually_countable_forall.2 fun i : ℕ × Pick w × ℕ => eventually_imp_distrib_left.2 (h.prime sound middle A1 (ρ i.1) i.2.1 (p := i.2.2))] with S deep fits has null fixed heavy c l late
  obtain ⟨n, fits⟩ := fits heavy
  have := error_pos_of_one_le w (one_le_normAt G one s) l
  rw [mul_assoc]
  exact on_fibres (F := S.fits.family) (small S fixed) (has.core (fun _ => id) _) ((sub_le_self _ (nsmul_nonneg w.grid.first.1 _)).trans (sub_le_self _ (le_ends · |>.1))) has.fast
    (has.fibres M) has.prime (by positivity) (fun p prime _ e => (null (n, c, p) prime fixed heavy (small S fixed) fits has _).mono e.le) (deep fixed heavy c l late)

end FormsAsCovers.Summit.Far.Short
