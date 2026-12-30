import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.WallDomination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FiniteNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Main

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests NumberField Filter Topology Exact
open Real (exp exp_pos)
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss IsFinite band)
open FormsAsCovers.Infinity.True (IsFamily AreBandCutoffProfiles)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Near (IsStrip IsBell AreClasses)
open GaussianFoundations.Ideles (Place)

variable {n N o k d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N] {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n}
  {S : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {κ : TheoryConstantsCost}

variable (N φ pr S κ) in
structure FactorBandData extends NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S where
  B : ℝ → P → ℝ
  ρ : ℝ → ℝ
  ζ : ℂ → ℝ → Class P
  suits : toNestedBandPair.Suits N φ ⟨B, [], []⟩ ρ
  base (s) : (B s).FactorsThrough (pr · |>.det)
  classes (s) : AreClasses N φ pr ρ s (B s) (ζ · s)
  norm (a s) {Q : Type} [Divisors Q] {σ : Q → P × ℝ} {d} [NeZero d] : Pulls σ → modelConstantsCost d ≤ κ → HasSomeNorm d ((ζ a s).pull (σ · |>.1)) (point (B s ∘ Prod.fst) Prod.snd ∘ σ)

namespace FactorBandData
variable (K : FactorBandData N pr S φ κ) (σ : Q → P) (l : List ((Q → P × ℝ) × ℂ)) (spare : List (Q → ℝ))

def plan : FactorListData Q n := ⟨(K.B · ∘ σ), l.map fun x => ⟨fun q => pr (x.1 q).1, x.2, fun s => (K.ζ x.2 s).pull (x.1 · |>.1), (x.1 · |>.2)⟩, spare⟩

variable (pr) in
structure AreFactors : Prop where
  pulls : Pulls σ
  family : IsFamily (pr <| σ ·)
  unit : ∀ υ ∈ spare, υ ∈ units Q
  each : ∀ x ∈ l, Pulls x.1 ∧ (x.1 · |>.2) ∈ units Q ∧ IsFamily (fun q => pr (x.1 q).1) ∧ (∀ q, (pr (x.1 q).1).det = (pr (σ q)).det) ∧ x.2 ∈ ({1, .I} : Finset ℂ)

variable {σ l spare} (h : AreFactors pr σ l spare)

theorem suits_pull : (K.pull h.pulls).Suits (pr := (pr <| σ ·)) N φ (K.plan σ l spare) K.ρ :=
  ⟨⟨K.suits.rank, K.suits.tame, h.family, K.suits.cutoff, (h.pulls.div <| K.suits.div ·),
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 (List.forall_mem_map.2 (h.each · · |>.2.1)), h.unit⟩, List.forall_mem_map.2 fun x i =>
      let ⟨a, _, fam, det, m⟩ := h.each x i
      ⟨⟨h.family, fam, det⟩, fun s => Near.extends_mono ((K.classes s).pull (σ := (x.1 · |>.1)) (fun _ c => a (Pulls.fst c)) fam _ m)
        fun q => (K.base s (det q)).ge.trans (le_max_left ..)⟩⟩, K.suits.good, fun s _ => K.suits.le s _, K.suits.one⟩

include h in
theorem hasSomeNorm [NeZero d] (le : modelConstantsCost d ≤ κ) (s) : ∀ x ∈ (K.plan σ l spare).classes s, HasSomeNorm d x.1 (point (K.B s ∘ σ) x.2) := by
  simp only [FactorListData.classes, plan, List.forall_mem_map]
  intro x i
  have := K.norm x.2 s (σ := thin (exp (-s)) ∘ x.1) (fun _ c => (h.each x i).1 (pulls_thin _ c)) le
  convert this using 1
  · rfl
  ext q
  simp [point, thin, Real.exp_neg, K.base s ((h.each x i).2.2.2.1 q), mul_comm]

include h in
theorem test_finite [NeZero d] (le : modelConstantsCost d ≤ κ) (s D) : (K.plan σ l spare).test d s D ∈ finites Q d :=
  Submodule.smul_mem (finites Q d) (exp (-s) ^ (K.plan σ l spare).lines.length) (lineTest_finite (K.hasSomeNorm h le s) D (spare.map (exp s • ·)))

end FactorBandData

theorem FactorListData.IsTrue.valid {K : FactorListData P n} {ρ} (h : K.IsTrue N φ pr ρ) (s) : ∀ x ∈ K.classes s, x.1.IsValid (frank n - 1) :=
  List.forall_mem_map.2 fun x i j u m => by
    obtain ⟨a, t, _, first, -, rest⟩ := (h.each x i).2 s
    obtain ⟨r, valid, e⟩ := rest j
    obtain m | m := Multiset.mem_add.1 (e ▸ m)
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
      exact (first i).1.smul _
    exact (valid u m).1

theorem HasSomeNorm.add [NeZero d] {ζ ξ : Class P} {U} : HasSomeNorm d ζ U → HasSomeNorm d ξ U → HasSomeNorm d (ζ + ξ) U
  | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, a.add b, by
    filter_upwards [h, k, Space.eventually_nef (Y := whole P) a, Space.eventually_nef (Y := whole P) b] with T h k a b fit nef
    exact ⟨_, (h fit (by convert add_mem nef b using 1; ext; dsimp; ring)).choose_spec.add (k fit (by convert add_mem nef a using 1; ext; dsimp; ring)).choose_spec⟩⟩

theorem HasSomeNorm.smul [NeZero d] {ζ : Class P} {U} (c : ℝ) : HasSomeNorm d ζ U → HasSomeNorm d (c • ζ) U :=
  .imp fun _ => .imp_right (·.mono fun _ h a b => ⟨_, (h a b).choose_spec.smul c⟩)

omit [Divisors P] in
theorem class_turn (c : ℝ) (ζ ξ : Class P) : -c • ζ + ξ = ξ + c • (-1 : ℝ) • ζ := by
  refine congrArg Class.mk (funext fun j => ?_)
  change (ζ.terms j).map (-c • ·) + ξ.terms j = ξ.terms j + ((ζ.terms j).map ((-1 : ℝ) • ·)).map (c • ·)
  rw [add_comm, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun t _ => congrArg (Term.mk t.f t.e) (show -c • t.Θ = c • (-1 : ℝ) • t.Θ by simp))

theorem eventually_factor_band_classes {bad α} (form : Grand.Cusp.IsForm bad α φ) (fam : IsFamily pr) (rank : 3 ≤ frank n) (all : IsFamily (Exact.moved k pr)) (tame : Cusp.IsTame N φ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {A : TubeFamily N (Exact.moved k pr) ε} {J : Type} {V F o a b η ψ ρ} (X : Suite (J := J) A V F o κ) {S} (R : NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S),
      A.IsBand o ψ V → F a = Cusp.weight N φ (ρ ·) → F b = Cusp.weight N (Complex.I • φ) (ρ ·) → AreBandCutoffProfiles η R.ψ ρ → η ≤ 1 / 30 → (∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal) →
      (∀ s, R.V s ≤ V ∘ Exact.place k (-s) ⊔ 0) → ∃ K : FactorBandData N pr S φ κ, K.toNestedBandPair = R ∧ K.ρ = ρ ∧ (∀ s, K.B s = V ∘ Exact.place k (-s)) ∧ ∀ z s, ∃ x y : ℝ,
        max |x| |y| ≤ exp ((frank n - 1) / 2 * -s) ∧ K.ζ z s = x • (X.ζ a).pull (Exact.place k (-s)) + y • (X.ζ b).pull (Exact.place k (-s)) := by
  obtain ⟨c, c', norm, h⟩ := Near.eventually_far form fam (by omega) all tame
  filter_upwards [h] with ε h A J V F o a b η ψ ρ X S R band ea eb prof small good le
  let x (z : ℂ) (s) := if z = 1 then (c s).re else -(c' s).im
  let y (z : ℂ) (s) := if z = 1 then (c s).im else (c' s).re
  refine ⟨⟨R, fun s => V ∘ Exact.place k (-s), ρ, fun z s => x z s • (X.ζ a).pull (Exact.place k (-s)) + y z s • (X.ζ b).pull (Exact.place k (-s)),
    ⟨⟨rank, tame, fam, ⟨(prof.cutoff.of_le (m := 1) (by simp)).locallyLipschitz, fun {t} ne => by rw [sub_zero]; linarith [prof.wide t ne]⟩,
      fun s => (pulls_place _).div (neg_mem_iff.1 (Space.mem_div (Y := whole _) band.concave)), nofun, nofun⟩, good, le, fun ne => prof.one _ (prof.narrow _ ne)⟩,
    fun s _ _ e => Near.band_eq_of_det_eq band e _, fun s => ?_, fun z s Q _ σ d _ pulls le => ?_⟩, rfl, rfl, fun _ => rfl, fun z s => ⟨_, _, ?_, rfl⟩⟩
  · convert h X band ea eb s using 2 with z
    by_cases e : z = 1 <;> simp only [x, y, e, ↓reduceIte]
    exact class_turn ..
  · have each (a) := hasSomeNorm (X.exact a) le X.convex (X.dominates _ (.inl rfl)).convex (σ := Prod.map (Exact.place k (-s)) id ∘ σ)
      ((pulls_place _).map.comp pulls)
    simpa only [Class.pull_add, Class.pull_smul, Class.pull_pull] using! ((each a).smul (x z s)).add ((each b).smul (y z s))
  by_cases e : z = 1
  · simp [x, y, e, ← (norm s).1, -mul_neg, Complex.abs_re_le_norm, Complex.abs_im_le_norm]
  · simp [x, y, e, ← (norm s).1, ← (norm s).2, -mul_neg, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Grand.Arith L] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {X : Total.Surface L n} (T : Total 𝓖 𝓗 X)

local notation "𝔭𝔯" => fun p => Prod.fst (Total.place T p)
local notation "𝔷" => fun p => Grand.Chain.z (Pair.det (Prod.fst (Total.place T p)))
local notation "𝔷′" => fun p => Grand.Chain.z (Grand.Chain.mirror (Pair.det (Prod.fst (Total.place T p))))

theorem _root_.FormsAsCovers.Summit.Cover.ArePencils.plus {P : Type} [Graph.Meets d P] {f s A B : P → ℝ} {a b x y} (h : Cover.ArePencils f s) (k : Cover.HasNumbers f s a b A)
    (l : Cover.HasDegrees f s x y B) (px : 0 ≤ x) (py : 0 ≤ y) : Cover.HasNumbers f s (a + x) (b + y) (A + B) := ⟨k.1.add l.1, add_nonneg k.2 l.2, fun {c} n => by
  have cross := (h.deg_mem l (n.cons k.1)).2
  rw [show Graph.cl (A + B) = Graph.cl A + Graph.cl B from map_add ..]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, mul_left_comm _ (Graph.cl A) c] at cross ⊢
  obtain ⟨⟨p, q, r⟩, u, v, w⟩ := And.intro (k.le n) ((h.numbers l px).le n)
  exact ⟨add_le_add p u, add_le_add q v, by linarith [mul_le_mul_of_nonneg_left p px, mul_le_mul_of_nonneg_left q py]⟩⟩

theorem finite_scale {p : Pair n} {s} : IsFinite (scale s p).det ↔ IsFinite p.det := and_congr (Grand.Chain.smul_z ..).congr_left (by simp [Near.scale_mirror])

theorem exists_cap_bands : ∃ C > 0, ∃ m : ℝ → T.P → ℝ, (∀ s, Cover.HasNumbers 𝔷 𝔷′ C (C * exp s) (m s)) ∧ ∀ᶠ o in atTop, ∀ {k} {V : Positions T.P k → ℝ},
    IsBase o (Exact.moved k 𝔭𝔯 · |>.det) 0 (-V) → IsConvex (-V) → ∀ᶠ K : ℝ in atTop, ∀ s, Fits (K • m s) (V ∘ Exact.place k (-s)) := by
  obtain ⟨j, C, pos, h⟩ := T.isSurface.exists_majorant
  choose m num l using fun s : ℝ => h (Exact.shrink _ (-s))
  refine ⟨C, pos, m, fun s => ?_, (eventually_ge_atTop j).mono fun o le k V ⟨_, M, bound⟩ concavity => (eventually_ge_atTop M).mono fun K large s => ?_⟩
  · simpa [show Grand.𝔸.absDet (Exact.shrink (Graph.base n) (-s)).1 = exp (-s) from
      (Real.exp_log (Grand.𝔸.absDet_pos _)).symm.trans (congrArg exp (neg_injective Exact.shrink_position)), Real.exp_neg] using num s
  have c := pulls_place (-s) concavity
  have size (p) : |V (Exact.place k (-s) p)| ≤ K * m s p := le_trans (by
    simpa using bound (Exact.place k (-s) p) _ ((num s).nonneg p) fun f => (l s p f).trans (mul_le_mul_of_nonneg_right (f.gauge_mono le) ((num s).nonneg p)))
    (mul_le_mul_of_nonneg_right large ((num s).nonneg p))
  exact ⟨-(V ∘ Exact.place k (-s)), ⟨IsConvex.zero.congr (by simp), (c.add c).congr (by simp [sub_eq_add_neg])⟩, by simpa⟩

variable {T} in
theorem isRim_of {a b C x : ℝ} {G u} (num : Cover.HasNumbers 𝔷 𝔷′ a b G) (fits : Fits G u) (pa : 0 ≤ a) (pos : 0 < C) (px : 0 ≤ x) (fast : a ≤ C * exp (x / 2))
    (slow : b ∈ Set.Ioc 0 (C * exp x)) (A : T.counted.Atlas) : IsRim A.model 𝔷 𝔷′ (12 * C) x u := by
  obtain ⟨H, dom, le⟩ := fits
  have e := exp_pos (-x); have pb := slow.1
  have rest := num.convex.const_mul zero_le_two
  have cH : IsConvex H := dom.convex
  have key : Cover.HasNumbers 𝔷 𝔷′ _ _ (exp (-x) • (H + (2 : ℝ) • G)) := (T.arePencils.of_le (B := H + (2 : ℝ) • G) (num.smul zero_le_three) (cH.add rest)
    (fun p => by dsimp; linarith [abs_le.1 (le p).1]) fun p => by dsimp; linarith [abs_le.1 (le p).1]).smul e.le
  have left : exp (-x) * (3 * a) ≤ 3 * C * exp (-x / 2) := by grw [fast, show -x / 2 = -x + x / 2 by ring, Real.exp_add]; linarith
  have right : exp (-x) * (3 * b) ≤ 3 * C := by grw [slow.2, Real.exp_neg]; exact le_of_eq (by field_simp)
  obtain ⟨c, m, wall⟩ := T.arePencils.narrow (X := A.model) rfl key (by positivity)
  have each {w p : ℝ} (pw : w ∈ Set.Icc 0 (12 * C)) (eq : 108 * C ^ 2 * exp (-x / 2) ≤ w * p) {N H} := wall (p := p) (N := N) (H := H) pw.1 (by
    have := pw.1
    grw [left, right, ← eq, pw.2]; nlinarith [show 0 < C ^ 2 * exp (-x / 2) by positivity])
  have fine {N H} := each (w := 12 * C * exp (-x / 8)) (p := 12 * C * exp (-(3 * x) / 8)) (N := N) (H := H)
    ⟨by positivity, mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))⟩
    (by rw [show -x / 2 = -x / 8 + -(3 * x) / 8 by ring, Real.exp_add]; nlinarith [show 0 < C ^ 2 * (exp (-x / 8) * exp (-(3 * x) / 8)) by positivity])
  refine ⟨exp (-x) • (H + (2 : ℝ) • G), ⟨((IsConvex.add dom.1 rest).const_mul e.le).congr fun _ => by dsimp; ring, ((IsConvex.add dom.2 rest).const_mul e.le).congr fun _ => by dsimp; ring⟩,
    smul_le_smul_of_nonneg_left (fun p => by dsimp; linarith [abs_le.1 (le p).1, abs_le.1 (le p).2]) e.le,
    .mono (fun _ _ t big => (each (w := 9 * C) (p := 12 * C * exp (-x / 2)) ⟨by positivity, by linarith⟩ (by linarith) t big).1) fun p => ?_, c, ⟨m.1, by linarith [m.2]⟩,
    key.convex, key.nonneg, .mono (fun _ _ t big => (fine t big).1) (le_of_eq (by module)), .mono (fun _ _ t big => (fine t big).2) (le_of_eq (by module))⟩
  have := (T.place p).1.det.mirror.z_nonneg
  dsimp; nlinarith [m.2.trans right]

set_option maxHeartbeats 600000 in
theorem eventually_exists_nestedBandPair {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (fam : IsFamily 𝔭𝔯) : ∀ᶠ o in atTop, ∀ {N} [NeZero N] {k ε η ψ ψ' V V' S} {l : ℝ → ℝ} {c}
    {A : TubeFamily N (Exact.moved k 𝔭𝔯) ε}, IsFamily (Exact.moved k 𝔭𝔯) → A.IsBand o ψ V → A.IsBand o ψ' V' → Continuous ψ → HasCompactSupport ψ → IsBell η ψ' → η < 1 / 16 → (∀ t, 2 * ψ' t ≤ ψ t) →
    (∀ 𝔭 ∉ (S : Finset (Place (Fld n))), ↑N ∉ 𝔭.asIdeal ∧ ↑A.d ∉ 𝔭.asIdeal) → 0 ≤ l → (∀ s ≥ -1, l s ≤ c * exp (s / 2)) →
      ∃ R : NestedBandPair (n := Graph.base n) (fun p => (T.place p).1.det) S, R.ψ = (ψ' · / 8) ∧ R.η = η ∧ (∀ B : T.counted.Atlas, R.AreFar B.model 𝔷 𝔷′) ∧ ∀ s,
        letI B := V' ∘ Exact.place k (-s) ⊓ (2⁻¹ : ℝ) • V ∘ Exact.place k (-s) - l s • fun p => (T.place p).1.chain.z
        R.V s = B ⊔ 0 ∧ IsStrip 𝔭𝔯 S R.ψ (-s) B := by
  obtain ⟨C, pC, m, num, rim⟩ := exists_cap_bands T
  filter_upwards [rim] with o rim N _ k ε η ψ ψ' V V' S l c A all outer inner cont compact bell small half good pos depth
  obtain ⟨W, base, concavity, -, wide⟩ := exists_wide all two o
  have strip (s) := (Near.isStrip_place hi two fam inner good (-s)).inside (Near.isStrip_place hi two fam outer good (-s)) fam (a := 2⁻¹) (by simp) (pos s) fun p =>
    (band_le_band_of_le (χ := fun t => 2⁻¹ * (ψ (t - -s) / 8)) (T.place p).1.det_fixed (bell.eighth.nonneg <| · - -s) (fun t => by linarith [half (t - -s)]) (by fun_prop)
      (compact.comp_homeomorph (.subRight (-s))).mul_right.mul_left).trans_eq (by simp only [band, mul_left_comm _ (2⁻¹ : ℝ), tsum_mul_left])
  refine ⟨.ofStrips (W := fun s => W ∘ Exact.place k (-s)) fam strip bell.eighth small (fun s p z q => ⟨z, ?_⟩)
    (fun s => (pulls_place _).div (neg_mem_iff.1 (Space.mem_div (Y := whole _) concavity))) fun s p f => ?_, rfl, rfl, fun B => ?_, fun s => ⟨rfl, strip s⟩⟩
  · have := inner.legs (Exact.place k (-s) p) (q.trans_le ((sub_le_self _ (mul_nonneg (pos s) (Grand.Chain.z_nonneg _))).trans (min_le_left ..)))
    rw [← (Infinity.Pole.legs_det _).1, ← (Infinity.Pole.legs_det _).2] at this
    exact ((finite_scale (s := -s)).1 ⟨(Grand.Chain.smul_z ..).trans z, this.1 ((Grand.Chain.smul_z ..).trans z)⟩).2
  · rw [Function.comp_apply, wide _ (by exact finite_scale.2 f)]
    simpa using! band_det_scale (s := -s) (ψ := wideBump) (T.place p).1
  intro y M pM
  obtain ⟨⟨K, pK, a, b, w⟩, E, pE, fits⟩ := And.intro ((eventually_gt_atTop 0).and ((rim inner.base inner.concave).and ((rim outer.base outer.concave).and (rim base concavity)))).exists
    (exists_wall_domination_constant (P := T.P))
  refine ⟨12 * (E * (K * C + |c| + M * exp y + M)), ((tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop).eventually_ge_atTop 0).mono fun j px => ?_⟩
  have pl : 0 ≤ l (y + j) := pos _
  have cz := T.arePencils.1.1.const_mul pl
  have deep : Fits (l (y + j) • 𝔷) (l (y + j) • fun p => (T.place p).1.chain.z) := by
    simp only [← (Infinity.Pole.legs_det _).1]
    exact ⟨_, ⟨cz.add cz, IsConvex.zero.congr (by simp)⟩, fun p => and_self_iff.2 (abs_of_nonneg (mul_nonneg pl (Grand.Chain.z_nonneg _))).le⟩
  suffices ∀ ⦃u⦄, Cover.IsSized (fun p => (T.place p).1.det) (M * exp (-j)) M u → ∀ {D}, Fits (E • (K • m (y + j) + l (y + j) • 𝔷 + exp (y + j) • |u|)) D →
      IsRim B.model 𝔷 𝔷′ (12 * (E * (K * C + |c| + M * exp y + M))) (y + j) D by
    have both {u} (sized : Cover.IsSized (fun p => (T.place p).1.det) (M * exp (-j)) M u) :=
      have unit : Fits (exp (y + j) • |u|) (exp (y + j) • u) := ⟨0, ⟨(IsConvex.of_unit (Submodule.smul_mem _ (exp (y + j)) sized.1)).congr (by simp),
        (IsConvex.of_unit (Submodule.smul_mem _ (-exp (y + j)) sized.1)).congr (by simp)⟩, fun _ => by simp; positivity⟩
      have up {V} (h : Fits (K • m (y + j)) V) := h.mono (le_add_of_le_of_nonneg (le_add_of_nonneg_right deep.nonneg) unit.nonneg)
      (fits (up (a _)) (up (b _)) (deep.mono (le_add_of_le_of_nonneg (le_add_of_nonneg_left (a _).nonneg) unit.nonneg)) (up (w _))
        (unit.mono (le_add_of_nonneg_left (add_nonneg (a _).nonneg deep.nonneg)))).imp (this sized) (this sized)
    exact ⟨(both (u := 0) ⟨zero_mem _, 0, zero_mem _, fun p => by
      have := (T.place p).1.det.z_nonneg; have := (T.place p).1.det.mirror.z_nonneg; simp; positivity⟩).1, fun _ k => (both k).2⟩
  intro u sized D fits
  have degrees : Cover.HasDegrees 𝔷 𝔷′ (exp (y + j) * (M * exp (-j))) (exp (y + j) * M) (exp (y + j) • |u|) := let ⟨v, mem, le⟩ := sized.le
    ⟨Divisors.smul_mem (exp_pos _).le (Divisors.sup_mem (Divisors.unit_mem sized.1) (Divisors.unit_mem (neg_mem sized.1))), smul_nonneg (exp_pos _).le (abs_nonneg u),
      _, Submodule.smul_mem _ (exp (y + j)) mem, fun p => (mul_le_mul_of_nonneg_left (le p) (exp_pos _).le).trans_eq (by dsimp; ring)⟩
  refine isRim_of ((T.arePencils.plus (T.arePencils.more ((num (y + j)).smul pK.le) pl le_rfl (by simp)) degrees (by positivity) (by positivity)).smul (by positivity)) fits
    (by positivity) (by positivity) px ?_ ⟨by positivity, ?_⟩ B
  · grw [depth _ (by linarith), ← le_abs_self c, mul_left_comm _ M, ← Real.exp_add, add_neg_cancel_right, mul_assoc E]
    gcongr E * ?_
    nlinarith [Real.one_le_exp (x := (y + j) / 2) (by positivity), mul_pos pK pC, mul_pos pM (exp_pos y)]
  rw [← sub_nonneg]; ring_nf; positivity

end FormsAsCovers.Summit.Fibres
