import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.TopBoxTwist
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.BoxSteps

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag Cost Real Filter Set Topology Generic.Prime
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P)

theorem exists_top_box : ∃ κ : ℕ, ∀ A : ℕ, ∀ ε > 0, ∃ c : ℝ, ∀ᶠ x : ℝ in atTop, ∀ (ξ R : ℝ) (Box F), κ * log x ≤ ξ → 2 * ξ ≤ R →
    AreStandard T Box A R (log x ^ (1 / 4 : ℝ)) → Fine R x F → AreBoxes T Box R (log x ^ (1 / 4 : ℝ))⁻¹ F →
      ∃ (Y : T.B.BandFlag) (y : Z → L.SubspaceFlag), T.FunctionalBoundedBy c Y ∧ Y.LawSupportedIn (Icc (-c) c) ∧ T.Imitates x R F Y ∧ CellIn P.IsSubspaceOfW y ∧ d2 Y (T.B.cells y) ≤ ε ∧
        ∀ z, T.B.ψ z ≠ 0 → Fits P (window ξ) 1 ε (y z) fun ω => F (z * (P.θ ω)⁻¹) := by
  obtain ⟨K, one, step⟩ := exists_step T
  obtain ⟨C, pC, box⟩ := T.eventually_boxOf
  obtain ⟨u, remote⟩ := eventually_atTop.1 (eventually_remote T)
  have reach := (Nat.ofNat_le_cast (α := ℝ)).2 T.le_reach
  refine ⟨10 * T.reach, fun A ε p => ?_⟩
  obtain ⟨b, big⟩ := exists_nat_gt (74 / ε)
  have pb : (0 : ℝ) < b := lt_trans (by positivity) big
  have nb : 0 < b := mod_cast pb
  have small {f : ℝ → ℝ} {a : ℝ} (c : Continuous f) (l : f 0 < a) : ∀ᶠ η in 𝓝[>] 0, f η ≤ a :=
    ((c.tendsto 0).eventually_le_const l).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, pη, η₁, η₂, η₃⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧ 105 ^ (2 * b ^ 2) * η ≤ ε / 2 ∧ (2 * b ^ 2 : ℕ) * √((48 * T.B.w + 140) * η) ≤ ε :=
    (eventually_mem_nhdsWithin.and ((small continuous_id one_pos).and ((small (by fun_prop) (by simpa)).and (small (by fun_prop) (by simpa))))).exists
  refine ⟨C * b + b + 2 * b ^ 2, ?_⟩
  filter_upwards [step, box, eventually_ge_atTop 1, eventually_ge_atTop ((b : ℝ) ^ 2),
    ((tendsto_rpow_atTop (y := 1 / 48) (by norm_num)).comp tendsto_log_atTop).eventually
      ((eventually_small K one (12 * A) pη).and ((eventually_ge_atTop 12).and (eventually_ge_atTop u)))]
    with x step box x₁ xb ⟨⟨δ, sm, err, mx⟩, v₁, v₂⟩ ξ R Box F far wide st f h
  have e₁ : log x ^ (1 / 4 : ℝ) = (log x ^ (1 / 48 : ℝ)) ^ 12 := by rw [← rpow_mul_natCast (log_nonneg x₁)]; norm_num
  have e₂ : (log x ^ (1 / 48 : ℝ)) ^ 48 = log x := by rw [← rpow_mul_natCast (log_nonneg x₁)]; norm_num
  rw [e₁] at st h
  simp only [Function.comp_apply] at sm err mx v₁ v₂
  generalize log x ^ (1 / 48 : ℝ) = v at st h sm err mx v₁ v₂ e₂
  rw [← inv_pow] at h
  rw [e₂, exp_log (by linarith)] at mx
  have vx : v ≤ log x := e₂ ▸ le_self_pow₀ (by linarith) (by norm_num)
  have rx := mul_le_mul_of_nonneg_right reach (log_nonneg x₁)
  obtain ⟨r, rfl⟩ : ∃ r, R = 5 * r := ⟨R / 5, by ring⟩
  push_cast at far
  have pe := sm.e_pos
  have le : 12 * v⁻¹ ≤ 1 := (mul_inv_le_iff₀ (by positivity)).2 (by linarith)
  have law {z} := diffuse (z := z) h ((pow_le_of_le_one pe.le (by linarith) (by norm_num)).trans (by linarith))
  let S : Source := ⟨1, -ξ, one_pos, le_rfl, by linarith⟩
  have suits : S.Suits x (5 * r) := ⟨pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ x₁),
    (le_log_iff_exp_le (by positivity)).1 (by rw [log_pow, log_inv]; push_cast; linarith), neg_le_neg (by linarith)⟩
  obtain ⟨cheap, imitates, -⟩ := box suits f h.constW b (fun z n => (law (Target.mem_of_source suits n)).1) nb xb
  have rem := remote ξ (by linarith)
  obtain ⟨scores, y, c, near, fit⟩ := stairs_fits (b := b) (d := √((48 * T.B.w + 140) * η)) (mod_cast nb)
    (fun t => T.lawSupportedIn_spread S (f.1.comp (· t)) (h.constW · t)) (F := fun z ω => F (z * (P.θ ω)⁻¹))
    (fun _ _ t => P.neutral_of_const (h.constW _ t).1) (rem.nonempty (r := 1 / 50) (by norm_num)) pη.le (fun t => by
      obtain ⟨N, n⟩ := exists_standard st v₁ (by linarith) t
      obtain ⟨Y, a₁, a₂, a₃, a₄⟩ := step sm n mx (isCopy h st.constW pe le t) (f.comp (· t)) (show S.h = 1 from rfl) suits
        (by simp only [S, inv_inv, neg_neg]; constructor <;> linarith) (by rw [inv_inv, Target.far]; constructor <;> linarith) ⟨err, η₁⟩
      exact ⟨_, Y, a₁, a₂, neg_neg ξ ▸ a₃, le_sqrt_of_sq_le ((T.d2_spread_le ..).trans a₄)⟩) (2 * b ^ 2)
  refine ⟨_, y, cheap.mono (by simp only [S, sqrt_one]; nlinarith), Eventually.mono scores fun _ m => ?_, imitates, c, near.trans η₃, fun z n =>
    ((fit z n).congr (η := ε / 2) (fun _ t => P.neutral_of_const (h.constW _ t).1) fun q i => ?_).mono (by linarith)⟩
  · push_cast at m; constructor <;> nlinarith [m.1, m.2]
  filter_upwards [rem.ae (by norm_num) q i] with v a
  obtain ⟨φ, round, d⟩ := exists_rounds (y := F (z * (P.θ (q, v))⁻¹)) (η := 0) nb fun t => (d2_self _).le
  obtain ⟨hz, z₁, z₂⟩ := targetProfileOn_ne_zero.1 n
  obtain ⟨q₁, q₂⟩ := abs_lt.1 (mem_around.1 i).2
  have d' := round.d2_le pb (by simp) (law ⟨mul_mem hz (inv_mem a.1), by
    simp only [Z.pos_mul, Z.pos_inv, P.pos_θ, abs_le]; constructor <;> linarith⟩).2
  refine le_trans (le_of_sq_le_sq (by simpa using Flag.dist_sq_le (α := L.Sub Unit) _ _) (d2_nonneg ..)) (((d2_triangle ..).trans (add_le_add d d')).trans ?_)
  rw [mul_zero, zero_add, div_le_iff₀ pb]; linarith [(div_lt_iff₀ p).1 big]

end FiniteCoverTheory.Generic
