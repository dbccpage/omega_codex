import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FibreValues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Summit.Transport (Test IsAmple size value)
open GaussianFoundations.Ideles (Place DegOne)

theorem flat_linear {P : Type} {T : Sheaves P} {U a χ M} {x : ℝ} (f : FlatAt T U U) (test : T.IsTest (fun _ => True) a χ) (pos : 0 ≤ x) :
    χ (T.twist (x • U) M) - χ M = x * (χ M - χ (T.twist (-U) M)) := by
  obtain ⟨R, one, dom⟩ := T.exists_dom f.1.1
  have div (y : ℝ) := Submodule.smul_mem _ y f.1.1
  have keep {y : ℝ} (p : 0 ≤ y) {M} := test_twist (M := M) (Sheaves.thick_liesOn U) (div y) (fun M on => ⟨T.cost R * (T.cost 1 * T.mass M), fun k => by
    have part := (dom.smul (c := k * y - ⌊k * y⌋₊) (a := 1)
      (abs_le.2 (by constructor <;> linarith [Nat.floor_le (mul_nonneg k.cast_nonneg p), Nat.lt_floor_add_one (k * y)]))).neg
    have := T.cost_cut_constant_pos one
    rw [one_mul] at part
    grw [show k • -(y • U) = -((k * y - ⌊k * y⌋₊) • U) + ⌊k * y⌋₊ • -U by module, T.twist_add part.div (nsmul_mem (neg_mem f.1.1) _), part.mass_le one, f.le _ on]⟩)
    (test.mono (by simp))
  have key {y : ℝ} (p : 0 ≤ y) : T.op (.X (y • U)) χ M = χ (T.cone (y • U) M) :=
    (Sheaves.thick_top.res_eq_op (Sheaves.eff_smul f.1 p) test.1 trivial).symm.trans <| Boundary.Flat.act_todd (div y) fun k => by
      rw [smul_neg, ← smul_assoc]; exact keep (nsmul_nonneg p k) ((Sheaves.liesOn_cone (Sheaves.eff_smul f.1 p) M).of_smul p)
  have e := Sheaves.eff_smul f.1 pos
  have first := test.1 (T.ext_cone e (T.twist (x • U) M)) trivial trivial trivial
  rw [T.cone_twist e (div x), ← keep pos ((Sheaves.thick_liesOn U).twist (x • U) ((Sheaves.liesOn_cone e M).of_smul pos))] at first
  simp only [← T.twist_add (neg_mem (div x)) (div x), neg_add_cancel, T.twist_zero] at first
  rw [first, ← key pos, Sheaves.thick_top.op_X_smul test trivial f.1.1, show T.op (.X U) χ M = χ (T.cone U M) by simpa using key zero_le_one]
  linear_combination -x * test.1 (T.ext_cone f.1 M) trivial trivial trivial

theorem isTest_points {P : Type} {T : Sheaves P} {a χ} {K : ℝ} (test : T.IsTest (fun _ => True) a χ) (pos : 0 < K) {l : List (P → ℝ)} (dom : ∀ υ ∈ l, T.Dom 1 (K • (υ ⊔ 0))) :
    T.IsTest (fun _ => True) ((T.price 1 / K) ^ l.length * a) (T.op (points l) χ) := by
  induction l with
  | nil => simpa [points]
  | cons υ l i =>
    obtain ⟨dom, rest⟩ := List.forall_mem_cons.1 dom
    convert ((Sheaves.normLE_todd_log le_rfl dom).2 Sheaves.thick_top (i rest)).smul K⁻¹ using 1
    · rw [abs_of_pos (inv_pos.2 pos), List.length_cons]; ring
    ext M
    rw [Pi.smul_apply, smul_eq_mul, ← Sheaves.op_X, ← Sheaves.thick_top.op_X_smul (i rest) trivial dom.div, inv_smul_smul₀ pos.ne', ← Sheaves.op_mul]; rfl

theorem chi_cone_sec {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H} (E : Y.Cx H) (x a g) :
    (RamanujanBound.Descent.cone (Shear.sec x a E)).obj.chi g = E.obj.chi (a + g) - E.obj.chi g :=
  .trans (finsum_congr fun _ => congrArg (_ * ENNReal.toReal ·) (RamanujanBound.Axes.Large.cohomologyLength_congr₂ (RamanujanBound.Descent.coneObj _).symm ..))
    ((congrFun (Grand.GradedComplexes.chi_cone E.2 _) g).trans (by rw [fwdDiff, add_comm]))

variable {n N d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero d] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

section
variable {P ι : Type} [Divisors P] {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} (D : Base B (total P) 𝒯) (l : List ((P → Pair n) × ℂ))

variable (N d φ) in
def HasDensities (Q : (Z → ℝ) → Prop) : Prop := ∀ᶠ T in theories P d, ∀ ⦃a χ V⦄, T.IsTest (fun _ => True) a χ →
  (∀ ⦃E⦄, T.Eff E → Tendsto (fun δ : ℝ => T.mass (T.cone (δ • E) V)) (𝓝[>] 0) (𝓝 0)) → IsThick D T V ∧ ∃ g, IsDensity N D φ l T χ V g ∧ Q g

end

set_option maxHeartbeats 800000 in
theorem exists_fibres [IsGauss (Fld n)] {Q : Type} [Divisors Q] {pr : Q → Pair n} (fam : IsFamily pr) (rank : 2 ≤ frank n) (tame : Cusp.IsTame N φ) :
    ∃ G : Q → ℝ, IsConvex G ∧ ∀ (d m : ℕ) [NeZero d] (r : ℝ), ∀ R ≥ (1 : ℝ), ∃ C ≥ 0, ∀ {P ι : Type} [Divisors P] {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)}
      [Countable 𝒯] {D : Base B (total P) 𝒯} {slow S J Good} {l : List ((P → Q) × ℂ)} {lines : List (P → ℝ)} {s : Set (PolarisedTester P × (Z → ℝ))},
      HasDegrees D slow → B.prime J ∉ S → l.length ≤ m → lines.length ≤ m →
      (∀ π ∈ l, Exact.Pulls π.1 ∧ IsFactor N D S (pr ∘ π.1) ∧ ‖π.2‖ ≤ 1) → HasDensities N d φ D (l.map (.map (pr ∘ ·) id)) Good → s.Countable →
      s ⊆ integrals N d φ D (l.map (.map (pr ∘ ·) id)) lines → ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {h} {E : Y.Cx H}, IsAmple (Y.all.rich H) h →
        (∀ π ∈ l, IsConvex (R • h.1 - G ∘ π.1)) → Transport.IsThick E → ∀ (L : (Y.all.axes H).Line), ∀ x > (0 : ℝ), L.deg.1 = x • D.fast →
          letI F := RamanujanBound.Descent.cone (Shear.sec L.x L.deg E)
          ∃ g, Good g ∧ (∀ t ∈ s, value (t.1 H) F = x * ∫ z, t.2 z * g z) ∧
            ∀ A > (0 : ℝ), ∀ K > (0 : ℝ), (convex P).Dominates h (A • slow) → (∀ υ ∈ lines, (convex P).Dominates h (K • (υ ⊔ 0))) →
              ∀ σ, |Z.pos σ| ≤ r → x * |g σ| ≤ C / (A * K ^ lines.length) * size h F := by
  obtain ⟨G, cG, bound⟩ := exists_bound fam rank tame
  refine ⟨G, cG, fun d m _ r R one => ?_⟩
  obtain ⟨⟨C, bound⟩, e, price⟩ := And.intro (bound d m r R one) (Sheaves.price_exists_degreeNormBound_eq_pow (Cox.const d 0))
  refine ⟨2 * |C| * (2 ^ e) ^ m * (2 * 1) ^ Cox.const d 0, by positivity, fun {P ι _ Z B 𝒯 _ D slow S J Good l lines s} deg good len few factors dens count sub => ?_⟩
  filter_upwards [polars_theory (Eventually.and dens <| ((eventually_countable_ball count).2 fun t i => (sub i).2).and <|
    (eventually_countable_forall.2 fun A : ℚ => eventually_imp_distrib_left.2 (bound (A := A) deg good len factors)).and <|
      eventually_theories_of_rich ((deg.light_of_steps J).and (deg.fast.eventually deg.fast.1))), polars_mem deg.pencil.1,
    (eventually_all_finite l.finite_toSet).2 fun π i => polars_mem (Space.mem_div ((factors π i).1 cG))] with H all mem memG X Y h E ample big thick L x pos eq
  have same := deg_polarOf ample
  have div := (div_theory _ Y).trans same
  obtain ⟨⟨dens, values, bound, light, flat⟩, M, rows, along⟩ := And.intro (all Y _ same) (exists_changePolarisation ample thick)
  have test : (theory (polarOf ample) Y).IsTest (fun _ => True) 1 Local.euler := Cox.isTest_chi ..
  obtain ⟨thick, g, dens, sol⟩ := dens (Sheaves.thick_top.exists_op test (points lines)).choose_spec along
  refine ⟨g, sol, fun t i => ?_, fun A pA K pK dom long σ near => ?_⟩
  · rw [← values t i div test thick dens, ← smul_eq_mul, ← map_smul]
    refine congrArg _ (funext fun g => ?_)
    rw [Pi.smul_apply, smul_eq_mul, fibreOf, ← flat_linear flat test pos.le, ← eq, ← Sheaves.twist_add _ (div.ge L.deg.2) (div.ge g.2), (rows g).1]
    exact (chi_cone_sec ..).trans (congrArg (· - _) (rows (L.deg + g)).1.symm)
  obtain ⟨a, lo, hi⟩ := exists_rat_btwn (half_lt_self pA)
  have pa := (half_pos pA).trans lo
  have pF := Transport.size_nonneg h (RamanujanBound.Descent.cone (Shear.sec L.x L.deg E))
  have := bound a pa (fun π i => nef_theory (big π i) (same.ge (sub_mem (R • h).2 (memG π i))))
    ((dom_theory (Y := Y) (same.ge (Submodule.smul_mem _ _ mem)) (by
      simpa [smul_smul, pA.ne'] using dom.smul (c := a / A) (a := 1) (by rw [abs_of_pos (by positivity), div_le_one pA]; exact hi.le))).mono one)
    ((isTest_points test pK fun υ i => dom_theory ⟨1, by simpa using long υ i⟩ (long υ i)).of_le (a := (2 ^ e) ^ m / K ^ lines.length) (by
      rw [price _ rfl, mul_one, mul_one, div_pow]; gcongr; exact one_le_pow₀ one_le_two)) (thick.slack J) dens
    (light pos pF fun k => by
      rw [mul_smul, ← eq, Nat.cast_smul_eq_nsmul]; exact (rows (-(k • L.deg))).2.trans_le (size_twists L E k)) near
  grw [this, show (theory (polarOf ample) Y).cost 1 = (2 * 1) ^ Cox.const d 0 from rfl]
  nth_grw 1 [le_abs_self C]
  grw [← lo]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Summit.Fibres
