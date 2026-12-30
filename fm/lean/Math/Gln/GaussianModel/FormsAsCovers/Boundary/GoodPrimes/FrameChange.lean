import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

namespace FormsAsCovers.Boundary.Good
open Grand Grand.Limit Grand.𝔸 Set Filter MeasureTheory
open scoped Matrix
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {h : GL (Fin n) 𝔸} {w : ℝ}

theorem exists_narrow (U : HasUnits c) (hw : 0 < w) : ∃ r > 0, ∀ (D : ℕ) [NeZero D] (φ : Test (Fin n) ℝ),
    (∀ x, φ x ≠ 0 → x ∈ Chain.box (r / D) (D : ℚ)⁻¹) → Tiny c fun p => half (c p) w φ - φ 0 * cutTime (c p) w := by
  let _ : HasField n := ⟨ℚ, n, (Half.dim_ne_zero c).bot_lt, by simp⟩
  refine tiny_half_narrow U (fun p => inv_surjective.forall.2 fun a φ => ?_) hw
  obtain ⟨k, ne, e⟩ : ∃ k : ℚ, k ≠ 0 ∧ a.1 = k.cast := ⟨a.1, a.ne_zero, rfl⟩
  have := (c p).G_shrink ne φ.val
  rw [← Chain.scalarGL_smul ne, ← Chain.multGL_eq_scalarGL ne e] at this
  simpa using this

theorem exists_half_le (U : HasUnits c) (U' : HasUnits fun p => h • c p) (hw : 0 < w) {g : Test (Fin n) ℝ} {K} (compact : IsCompact K)
    (mem : ∀ x, g x ∈ Icc 0 1) (zero : g 0 = 0) (supp : Function.support g ⊆ K) :
    ∃ w' > 0, ∃ Z, Tiny c Z ∧ ∀ p, half (h • c p) w (h • g) ≤ half (c p) w' g + Z p := by
  have move (p) {φ : Test (Fin n) ℝ} (z : φ 0 = 0) : half (h • c p) w (h • φ) = (c p).upto (cutRadius (h • c p) w) φ := by simp [half, Tube.upto_smul, z]
  have cont : Continuous fun x : Fin n → 𝔸 => h.1 *ᵥ x := by fun_prop
  obtain ⟨r, hr, narrow⟩ := exists_narrow U' hw
  obtain ⟨D, ne, den⟩ := (divisible_ne_zero.and (eventually_subset_lattice ((Chain.isCompact_box 1 6⁻¹).image (continuous_finite.comp cont)))).exists
  have : NeZero D := ⟨ne⟩
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (show 0 < r / D by positivity) ‖realMap h.1‖
  have hw' : 0 < min δ 1 / 2 := by positivity
  obtain ⟨Q, sub, compactQ, out, O, near, compactO, C, Z, tiny, dirty⟩ := exists_dirty_compact U hw'
  rw [mul_div_cancel₀ _ two_ne_zero] at sub
  obtain ⟨ψ, one, unit, -, inside⟩ := Test.exists_plateau compactQ ((isOpen_ne (x := 0)).inter
    (((isOpen_Iio (a := r / D)).preimage (continuous_real.comp cont).norm).inter ((isOpen_lattice (q := (D : ℚ)⁻¹) (by simpa)).preimage (continuous_finite.comp cont))))
    fun x m => ⟨ne_of_mem_of_not_mem m out, lt_of_le_of_lt (b := ‖realMap h.1‖ * δ) (by
      dsimp only [Function.comp]; grw [real_mulVec, ContinuousLinearMap.le_opNorm, (sub m).1, min_le_left]) small,
      den _ ⟨x, ⟨(sub m).1.trans (min_le_right ..), (sub m).2⟩, rfl⟩⟩
  have z : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun m => (inside m).1 rfl
  have early : Tiny c fun p => half (h • c p) w (h • ψ) := by
    simpa [Tiny, fibre, z] using narrow D (h • ψ) fun x ne => by
      have := (inside (subset_tsupport ψ ne)).2
      rw [← Tube.mulVec_inv h x]
      exact ⟨le_of_lt this.1, this.2⟩
  obtain ⟨θ, hill⟩ := Bars.exists_isPositiveDefiniteBump near
  obtain ⟨A, hA, compare⟩ := hill.exists_real_le compact
  refine ⟨_, hw', _, (((early.mul |C|).add tiny).mul A).abs, fun p => ?_⟩
  rw [move p zero]
  obtain l | l := le_total (cutRadius (h • c p) w) (cutRadius (c p) (min δ 1 / 2))
  · exact le_add_of_le_of_nonneg (Half.upto_mono (mem · |>.1) l) (abs_nonneg _)
  have i := (c p).fwd.integrates (cutRadius (c p) (min δ 1 / 2)) (cutRadius (h • c p) w)
  have last : _ ≤ half (h • c p) w (h • ψ) := (Bars.real_le_integral i (unit · |>.1) fun x m => (one x m).ge).trans (by
    rw [← (c p).upto_sub l, move p z]; exact sub_le_self _ (half_nonneg _ (unit · |>.1) z))
  have middle := compare ((c p).isTransform (cutRadius (c p) (min δ 1 / 2)) (cutRadius (h • c p) w)) 0
  simp only [zero_add, preimage_id'] at middle
  rw [← sub_le_iff_le_add']
  refine ((c p).upto_sub l g).trans_le (le_trans ?_ (le_abs_self _))
  grw [Bars.integral_le_real i compact (mem · |>.2) supp, middle, Bars.integral_le_real i compactO hill.le_one fun _ => hill.mem, dirty, ← last, ← le_abs_self]

end FormsAsCovers.Boundary.Good
