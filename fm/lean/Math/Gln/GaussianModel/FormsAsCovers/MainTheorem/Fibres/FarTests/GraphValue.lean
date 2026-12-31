import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.Profile
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.ValueFromBandProfiles

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close FormsAsCovers.Summit.Cover NumberField Filter Topology MeasureTheory
open Grand (HasField Fld Chain)
open Grand.Limit (Divisors)
open GaussianFoundations.Ideles (Place DegOne)

variable {Y : GaussianFoundations.Flow}

theorem eq_zero_of_vanishes_on_slab {F : Type} [Field F] [NumberField F] {Fr : DegOne F → Y} {ρ : Recurrence F} (cheb : IsChebotarev Fr) (lie : Y.Lie) {f} (h : ρ.Holds Fr f) {x r : ℝ}
    (pos : 0 < r) (zero : ∀ z, |Y.pos z - x| < r → f z = 0) : f = 0 := by
  have := ρ.finiteDimensional_solutions cheb lie
  let W (r : ℝ) : Submodule ℝ (ρ.solutions Fr) := ⟨⟨⟨{f | ∀ z, |Y.pos z| < r → f.1 z = 0}, fun a b z l => by simp [a z l, b z l]⟩, by simp⟩, fun c _ a z l => by simp [a z l]⟩
  obtain ⟨_, ⟨s, ps, rfl⟩, top⟩ := (wellFounded_gt (α := Submodule ℝ (ρ.solutions Fr))).has_min (W '' Set.Ioi 0) ⟨_, r, pos, rfl⟩
  have key {x r : ℝ} (pos : 0 < r) (zero : ∀ z, |Y.pos z - x| < r → f z = 0) (z) (l : |Y.pos z - x| < s) : f z = 0 := by
    have e : W s = W (min r s) := eq_of_le_of_not_lt (fun _ m z l => m z (lt_min_iff.1 l).2) (top _ ⟨_, lt_min pos ps, rfl⟩)
    have m : ⟨_, h.left (Y.real x)⟩ ∈ W (min r s) := fun z l => zero _ (by simpa [Y.pos_mul, Y.pos_real] using (lt_min_iff.1 l).1)
    simpa using e.ge m ((Y.real x)⁻¹ * z) (by simpa [Y.pos_mul, Y.pos_real, neg_add_eq_sub] using l)
  have step {x y : ℝ} (l : |y - x| < s) (zero : ∀ z, |Y.pos z - x| < s → f z = 0) := key (x := y) (sub_pos.2 l) fun z k => zero z (by linarith [abs_sub_le (Y.pos z) y x])
  have const : IsLocallyConstant fun x => ∀ z, |Y.pos z - x| < s → f z = 0 := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (eventually_abs_sub_lt x ps).mono fun y l => propext ⟨step (abs_sub_comm y x ▸ l), step l⟩
  exact funext fun z => (const.apply_eq_of_preconnectedSpace x (Y.pos z)).mp (key pos zero) z (by simpa)

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [Divisors P] {Fr : DegOne (Fld n) → Y} {c : P → Chain n} {S : Finset (Place (Fld n))}

namespace NestedBandPair
variable (R : NestedBandPair c S)

@[fun_prop] theorem continuous_window (e) : Continuous (R.window e) := by have := R.smooth.1.continuous; unfold window; fun_prop

theorem window_near {e x} (h : R.window e x ≠ 0) : |x| ≤ R.η := abs_neg x ▸ R.narrow (left_ne_zero_of_mul h)

theorem compact_window (e y) (θ : Y → ℝ) : HasCompactSupport fun z => θ z * R.window e (Y.pos z - y) := compact_of_near fun _ z => R.window_near (right_ne_zero_of_mul z)

theorem exists_theta (G : Graphs Fr c) (ρ : Recurrence (Fld n)) (cheb : IsChebotarev Fr) (lie : Y.Lie) {y : ℝ} (near : |y| ≤ 1 / 2) (e)
    (μ : Module.Dual ℝ (ρ.solutions Fr)) : ∃ x ∈ thetas G, ∀ f h, ∫ z, x.1 z * R.window e (Y.pos z - y) * f z = μ ⟨f, h⟩ := by
  have := ρ.finiteDimensional_solutions cheb lie; have := Y.continuous_pos
  have int {θ f : Y → ℝ} (a : Continuous θ) (b : Continuous f) : Integrable fun z => θ z * R.window e (Y.pos z - y) * f z :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (R.compact_window e y θ).mul_right
  let Λ : ρ.solutions Fr →ₗ[ℝ] thetas G →ₗ[ℝ] ℝ := .mk₂ ℝ (fun f x => ∫ z, x.1.1 z * R.window e (Y.pos z - y) * f.1 z)
    (fun f g x => by simpa [mul_add] using integral_add (int (of_thetas x.2).1.1 f.2.1) (int (of_thetas x.2).1.1 g.2.1))
    (fun r f x => by simp [mul_left_comm _ r, integral_const_mul])
    (fun f x x' => by simpa [add_mul] using integral_add (int (of_thetas x.2).1.1 f.2.1) (int (of_thetas x'.2).1.1 f.2.1)) fun r f x => by simp [mul_assoc, integral_const_mul]
  suffices Function.Injective Λ by
    obtain ⟨x, eq⟩ := LinearMap.flip_surjective_iff₁.2 this μ
    exact ⟨x, x.2, fun f m => LinearMap.congr_fun eq ⟨f, m⟩⟩
  refine (injective_iff_map_eq_zero Λ).2 fun f zero => ?_
  have cont := f.2.1
  have key {ψ} (w : Period.Window (3 / 4) 0 ψ) : ∫ z, ψ z * R.window e (Y.pos z - y) * f.1 z = 0 :=
    Period.eq_zero_of_le_mul (C := ∫ z, |1 * R.window e (Y.pos z - y) * f.1 z|) (eventually_mem_nhdsWithin.mono fun ε pos => by
      obtain ⟨θ, early, close, M, p, h⟩ := G.dense w ε pos
      choose u h using h
      rw [← sub_zero (∫ _, _), ← show ∫ z, θ z * R.window e (Y.pos z - y) * f.1 z = 0 from LinearMap.congr_fun zero ⟨(θ, u), Submodule.subset_span ⟨early, M, p, h⟩⟩,
        ← integral_sub (int w.1.2 cont) (int early.1 cont), ← integral_mul_const]
      refine abs_integral_le_integral_abs.trans (integral_mono ((int w.1.2 cont).sub (int early.1 cont)).abs ((int continuous_const cont).abs.mul_const ε) fun z => ?_)
      obtain o | o := eq_or_ne (R.window e (Y.pos z - y)) 0
      · simp [o]
      dsimp only
      grw [mul_assoc, mul_assoc, ← sub_mul, abs_mul, abs_sub_comm, close z (by linarith [R.window_near o, R.small, abs_sub_abs_le_abs_sub (Y.pos z) y]), one_mul, mul_comm])
  have all := Period.eq_zero_of_profiles (f := fun z => R.window e (Y.pos z - y) ^ 2 * f.1 z) (by fun_prop) fun ψ a =>
    (congrArg _ (funext fun z => by dsimp; ring)).trans <| key ⟨a.mul (f := fun z => R.window e (Y.pos z - y)) (by fun_prop) fun _ => mul_nonneg (R.nonneg.1 _) (Real.exp_pos _).le,
      fun {z} o => by rw [sub_zero]; linarith [R.window_near (left_ne_zero_of_mul o), R.small, abs_sub_abs_le_abs_sub (Y.pos z) y]⟩
  obtain ⟨r, pos, ne⟩ := Metric.eventually_nhds_iff.1 (((R.continuous_window e).tendsto 0).eventually_ne (b₂ := 0) (by simpa [window] using R.pos.ne'))
  exact Subtype.ext (eq_zero_of_vanishes_on_slab cheb lie f.2 (x := y) pos fun z l => by simpa [@ne (Y.pos z - y) (by simpa)] using all z)

end NestedBandPair
end FormsAsCovers.Summit.Fibres
