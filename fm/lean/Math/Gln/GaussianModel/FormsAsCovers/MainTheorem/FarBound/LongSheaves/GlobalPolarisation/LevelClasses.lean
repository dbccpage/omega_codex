import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.PureTestApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.HilbertTestDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.LevelIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.TestsWithoutThickness

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open RamanujanBound Filter Topology Transport _root_.FormsAsCovers.Summit.Far.Line
open Scales (Band LinePolynomialData IsThickOnMajorant Lies)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Bound.Flat (Values)
open Fibres (polars)

variable {P₀ P ι S : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Ring S] [Algebra ℚ S] [BigLength S] {d₀ d w i : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀}
  {X : Summit.Model P d} {f : Product ι X₀ X} {H₀ : (convex P₀).Convex} {H : (convex P).Convex} {L : Levels f.lines H₀ H} {E : (X.self.all.axes H).Mod S} {C G : P → ℝ} {R K B : ℝ}

local notation "𝐀" => X.self.all.rich H

theorem ends_eq (q : f.lines.Fits H₀ H) : q.ends.1 = tips f := (Submodule.coe_sum ..).trans (tips_eq f).symm

theorem slope_up (q : f.lines.Fits H₀ H) (A : Deg H₀) : f.slope (q.up A).1 = 0 := f.lines.slope_fst A.1

theorem slope_le_add (q : f.lines.Fits H₀ H) {g h : Deg H} (A) (c : IsConvex g.1) (le : ∀ p, g.1 p ≤ h.1 p + (q.up A).1 p + K * tips f p) (e) : f.slope g.1 e ≤ f.slope h.1 e + K := by
  rw [← ends_eq q] at le
  have ends : f.slope q.ends.1 = fun _ => 1 := by simpa only [Lines.Fits.offset, one_smul] using! q.slope_offset (c := fun _ => 1)
  have : f.slope g.1 e ≤ f.slope (h.1 + (q.up A).1 + K • q.ends.1) e := f.slope_le (g := h + q.up A + K • q.ends) c le e
  simpa only [map_add, map_smul, slope_up, ends, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_zero] using this

theorem slope_le (q : f.lines.Fits H₀ H) {g : Deg H} (c : IsConvex g.1) (le : ∀ p, g.1 p ≤ g.1 (middle f p) + K * tips f p) (e) : f.lines.slope g.1 e ≤ K :=
  (slope_le_add q (h := 0) (q.mid g) c (fun p => (le p).trans_eq (congrArg (· + _) (zero_add _).symm)) e).trans_eq (by simp)

theorem thick_on_majorant_of_has (has : L.Has E) : IsThickOnMajorant E :=
  (thickOn_iff Exact.direction_nonneg).2 (tendsto_thin_equations L.ample L.nonneg Exact.direction_nonneg (L.large _) ((thickOn_iff_loss L.ample L.nonneg).1.1 has.1))

namespace Walls
variable {b : Band P} {k : List (LinePolynomialData d b)} (W : Walls f k)

def value (w : ℕ) (E : (X.self.all.axes H).Mod S) : ℝ := W.test w H (Lift.partAlongDirection E).obj.chi

theorem value_eq (thick : IsThickOnMajorant E) : W.value w E = W.test w H E.obj.chi :=
  add_right_cancel ((Scales.test_ext _ ((IsExt.biprod E E).of_iso (Lift.ripe_iso_of_isThickOnMajorant thick).some.symm (.refl _) (.refl _))).symm.trans (Scales.test_ext _ (.biprod E E)))

theorem value_ext {E F Q : (X.self.all.axes H).Mod S} (e : IsExt E F Q) : W.value w F = W.value w E + W.value w Q := Scales.test_ext _ (e.map _)

namespace Bounded
variable {W}

theorem abs_value_le (h : W.Bounded w H C G R K B) (B0 : 0 ≤ B) (K0 : 0 ≤ K) {p} (am : IsAmple 𝐀 p) (big : IsConvex (R • p.1 - (W.U.1 + G))) (long : IsConvex (R • p.1 - K • tips f))
    (on : Lies C E) : |W.value w E| ≤ B / K ^ Fintype.card ι * cost d 1 * size p E :=
  Lift.abs_test_ripe_le_size (t := (W.test w H ·.obj.chi)) am (by positivity) (fun _ s => h am (by simpa using! am.nef) s.1 (Set.forall_mem_singleton.2 s.3) big long) Scales.off_zero on

variable (h : W.Bounded w H C G R (4 ^ i) B) (one : 1 ≤ R) (big : IsConvex (R • L.h.1 - (W.U.1 + G)))
include h one big

theorem le (thick : IsThickOnMajorant E) (on : Lies C E) : |W.test w H E.obj.chi| ≤ L.norm B i * size (L.pol i) E := by
  refine h (L.ample_pol i) (by simpa using! (L.ample_pol i).nef) thick (Set.forall_mem_singleton.2 on) ((big.add ((convex_tips f).const_mul (c := R * 4 ^ i) (by positivity))).congr fun _ => ?_)
    (((IsConvex.const_mul L.ample.nef (zero_le_one.trans one)).add (((convex_tips f).const_mul (c := 4 ^ i) (by simp)).const_mul (sub_nonneg.2 one))).congr fun _ => ?_) <;>
    simp [Levels.pol, ends_eq] <;> ring

theorem value_le (B0 : 0 ≤ B) (on : Lies C E) : |W.value w E| ≤ L.norm (B * cost d 1) i * size (L.pol i) E :=
  (Lift.abs_test_ripe_le_size (t := (W.test w H ·.obj.chi)) (L.ample_pol i) (div_nonneg B0 (by simp)) (fun _ s => h.le one big s.1 s.3) Scales.off_zero on).trans_eq (by unfold Levels.norm; ring)

end Bounded

theorem eventually_capped [f.IsPerfect] (one : 1 ≤ R) : ∀ᶠ B in atTop, ∀ n n', ∀ᶠ j : ℕ in atTop, ∀ (m : ℕ) ⦃C⦄, b.Under j ((2 ^ m : ℕ) / 2) C (Scales.lines k) → ∀ᶠ H in polars P,
    ∀ (s : IsStable f H) ⦃H₀⦄ ⦃L : Levels f.lines H₀ H⦄ ⦃p⦄, IsAmple (X.self.all.rich H) p → 0 ≤ p.1 → (∀ D : Deg H, ∃ c : ℝ, D.1 ≤ c • p.1) →
      IsConvex (R • L.h.1 - (W.U.1 + W.round (2 ^ m))) →
      IsConvex (R • (s.deg m p).1 - (b.U + W.S + (4 ^ n' * 2 ^ m : ℝ) • (b.Z + b.z))) → (∀ (V : Values) (E : (X.self.all.axes H).Mod V.R), L.Has E → Lies C E) →
        IsCapped L p (W.test (2 ^ m) H) n n' B := by
  filter_upwards [W.eventually_low (one_pos.trans_le one), W.eventually_broad (one_pos.trans_le one)] with B low broad n n'
  filter_upwards [low (n' + n)] with j low m C under
  filter_upwards [low _ (by simp) under, broad] with H low broad s H₀ L p am pos large big scale on S _ _ _ E
  exact ⟨fun i l has => (low i l).le one big (thick_on_majorant_of_has has) (on ⟨S⟩ E has), fun thick => broad s m n' am pos large scale thick⟩

end Walls

variable (L)

theorem exists_low {F q : Deg H} (nef : F ∈ (𝐀).nef) (F0 : 0 ≤ F.1) (am : IsAmple 𝐀 q) (q0 : 0 ≤ q.1) (large : ∃ c : ℝ, L.h.1 ≤ c • q.1) (kill) : letI g := L.fits.up (L.fits.mid L.h)
    ∃ L' : Levels f.lines H₀ H, L'.kill = kill ∧ L.fits.mid L'.h = L.fits.mid (L.h + F) ∧ (∀ e, f.lines.slope L'.h e ≤ 1 + f.lines.slope F e) ∧
      L'.h - ((2⁻¹ : ℝ) • g + F) ∈ (𝐀).nef ∧ q + g + F - L'.h ∈ (𝐀).nef ∧ L'.h.1 ≤ ↑(q + g + F) := by
  obtain ⟨⟨c, large⟩, K, -, dom⟩ := And.intro large (am.eventually L.h).exists
  obtain ⟨ε, ε0 : 0 < ε, half, slope, x, y⟩ := (eventually_mem_nhdsWithin.and <| (eventually_mul_le 2 one_pos).and <|
    (eventually_all.2 fun e => eventually_mul_le (f.slope L.h e) one_pos).and <| (eventually_mul_le c one_pos).and (eventually_mul_le K one_pos)).exists
  have cg : L.fits.up (L.fits.mid L.h) ∈ (𝐀).nef := convex_middle f L.ample.nef; have g0 : 0 ≤ (L.fits.up (L.fits.mid L.h)).1 := fun p => L.nonneg (middle f p)
  have rest : 0 ≤ 1 - ε := by linarith
  have low : ε • L.h.1 ≤ ↑(ε • L.h + ((1 - ε) • L.fits.up (L.fits.mid L.h) + F)) := le_add_of_nonneg_right (add_nonneg (smul_nonneg rest g0) F0)
  refine ⟨⟨L.fits, _, kill, (L.ample.smul ε0).imp fun _ => .imp_right fun k => Set.mem_of_eq_of_mem (add_sub_right_comm ..) (add_mem k (add_mem ((𝐀).nef.smul_mem rest cg) nef)),
    (smul_nonneg ε0.le L.nonneg).trans low, fun D => (L.large D).elim fun a l => ⟨|a| / ε, ?_⟩⟩, rfl, ?_, fun e => ?_, ?_, ?_, ?_⟩
  · grw [← low, smul_smul, div_mul_cancel₀ _ ε0.ne', l]; exact smul_le_smul_of_nonneg_right (le_abs_self a) L.nonneg
  · simp only [map_add, map_smul, L.fits.mid_up]; module
  · simpa [slope_up, mul_comm ε] using slope e
  · convert add_mem ((𝐀).nef.smul_mem ε0.le L.ample.nef) ((𝐀).nef.smul_mem (r := 2⁻¹ - ε) (by linarith) cg) using 1; module
  · convert add_mem ((𝐀).nef.smul_mem ε0.le (add_mem dom cg)) ((𝐀).nef.smul_mem (sub_nonneg.2 y) am.nef) using 1; module
  rw [add_assoc q]
  exact add_le_add (show ε • L.h.1 ≤ _ by grw [large, smul_smul, mul_comm]; exact smul_le_of_le_one_left q0 x) (add_le_add (smul_le_of_le_one_left g0 (sub_le_self 1 ε0.le)) le_rfl)

variable (L' : Levels f.lines H₀ H) {A : Deg H} (cA : A ∈ (X.self.all.rich H).nef) (A0 : 0 ≤ A.1) (kill : Set (Axes.Form (X.self.all.deg H)))

def mean : Levels f.lines H₀ H :=
  have low : (2⁻¹ : ℝ) • L.h.1 ≤ ↑((2⁻¹ : ℝ) • L.h + ((2⁻¹ : ℝ) • L'.h + A)) := le_add_of_nonneg_right (add_nonneg (smul_nonneg (by simp) L'.nonneg) A0)
  ⟨L.fits, (2⁻¹ : ℝ) • L.h + ((2⁻¹ : ℝ) • L'.h + A), kill, (L.ample.smul (inv_pos.2 two_pos)).imp fun _ => .imp_right fun k =>
    Set.mem_of_eq_of_mem (add_sub_right_comm ..) (add_mem k (add_mem ((𝐀).nef.smul_mem (by simp) L'.ample.nef) cA)), (smul_nonneg (by simp) L.nonneg).trans low,
    fun D => (L.large D).elim fun a l => ⟨|a| * 2, by grw [← low, smul_smul, mul_inv_cancel_right₀ two_ne_zero, l]; exact smul_le_smul_of_nonneg_right (le_abs_self a) L.nonneg⟩⟩

variable {L L'}

theorem suits_of {A : Deg H₀} {D : Lift.Support 𝐀} (eq : D.h = L.pol i) (finite : D.charts.Finite) (nef : 2 • L'.h - L.h ∈ (𝐀).nef)
    (gap : (L.fits.mid L'.h - L.fits.mid L.h).1 ∈ Set.Icc 0 A.1) (has : ∀ {V : Values} {Q : (X.self.all.axes H).Mod V.R}, Wide.IsKilled L' Q → D.Has Q) : Wide.Suits L' A i D := by
  refine ⟨finite, ?_, fun x => ?_, by rwa [eq, L.mid_pol], has⟩ <;> rw [eq]
  · convert add_mem nef ((𝐀).nef.smul_mem (r := (4 ^ i : ℝ)) (by simp) L.fits.convex_ends) using 1; unfold Levels.pol; module
  have : 0 ≤ f.lines.breadth x L.h := f.lines.width x L.ample.nef
  rw [Levels.pol, map_add, map_smul, Lines.Fits.breadth_ends, smul_eq_mul]; linarith [pow_pos (four_pos (α := ℝ)) i]

end FormsAsCovers.Summit.Far.Global
