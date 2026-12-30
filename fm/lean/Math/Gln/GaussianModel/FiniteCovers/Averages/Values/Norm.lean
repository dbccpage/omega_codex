import Gln.GaussianModel.FiniteCovers.Averages.Values.BackgroundExistence

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver window log_prime_pos)
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.Motives.Values (surplus)
open LieCells

variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Frobenius D Z} {m : Z → L.SubspaceFlag}

namespace LieCells

variable (T) in
theorem mean_norm_sq {N ε b e : ℝ} (h : Marked m) (bound : ∀ t z, ‖T.avg m t z‖ ≤ N) (one : 1 ≤ N) (κ) (p : 0 < e) (l : b * ε ≤ e) (small : e ≤ 1) :
    ∃ a, ∀ {Z' t S} {q : Onto Z Z'} {A}, Probing T m t (e ^ 2) S κ q A → A.b = b → A.ε = ε → ∀ {ξ}, A.R ^ 7 ≤ exp ξ →
      ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ 13 * N ^ 2 * e := by
  let Q (y : L.SubspaceFlag) := y.LawSupportedIn (Icc (-b) b) ∧ y.mean = 0 ∧ ∀ τ, |surplus y τ - κ τ| ≤ ε
  refine ⟨min (‖Classical.epsilon Q‖ ^ 2) (N ^ 2), ?_⟩
  rintro Z' t S q A k rfl rfl ξ far
  obtain ⟨P⟩ := k.probed
  have x : P.x ^ 7 ≤ A.ε := by linarith [P.le_pow 1 7, P.x_le]
  have sq (z) : ‖T.avg m t z‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (Flag.norm_nonneg _) (bound t z) 2
  have := A.bddFlags_Y.comp q.hom.continuous.measurable
  refine (Nearly.integral_le (c := 11 * N * e) (ε := 2 * e) ((((P.law far).onto q).and (Nearly.of_integral (c := e) (ε := e)
    (this.d2 (by fun_prop)).integrable (.of_forall fun _ => d2_nonneg ..) p ((k.near ξ).trans_eq (_root_.sq e)))).mono
    (by nlinarith [A.one_le_b, A.ε_pos]) fun z ⟨a, d⟩ => ?_) (by positivity) (sq_nonneg N)
    fun z => abs_sub_le_of_nonneg_of_le (by positivity) (sq z) (by positivity) (min_le_right ..)).trans
    (by rw [probReal_univ]; nlinarith [mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ N * e)])
  have u : Q (A.Y (q z)) := ⟨A.cellLawSupportedInIcc _, A.mean_Y _, fun τ => (a τ).trans x⟩
  have v := Classical.epsilon_spec ⟨_, u⟩
  have le {y y'} (u : Q y) (v : Q y') := sq_norm_le_of_surplus (e := 2 * A.ε) u.1 u.2.1 v.1 v.2.1 A.b_pos.le fun τ => by
    linarith [abs_le.1 (u.2.2 τ), abs_le.1 (v.2.2 τ)]
  have n := abs_le.1 ((Flag.abs_norm_sub_le (A.Y (q z)) (T.avg m t z)).trans d)
  have c : |‖T.avg m t z‖ ^ 2 - ‖A.Y (q z)‖ ^ 2| ≤ 3 * N * e := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _)), abs_sub_comm]
    exact mul_le_mul (by linarith [bound t z]) (abs_le.2 n) (abs_nonneg _) (by positivity)
  rw [← min_eq_left (sq z)]; refine (abs_min_sub_min_le_max ..).trans (max_le (abs_le.2 ?_) (by simp; positivity))
  constructor <;> linarith [le u v, le v u, abs_le.1 c, mul_le_mul_of_nonneg_right one p.le]

variable (T) in
theorem norm_avg_le {B ξ : ℝ} (h : IsMarking B ξ m) (t z) : ‖T.avg m t z‖ ≤ (|B| + 1) * (8 * |ξ| + 4) :=
  (T.norm_avg_le h.marked t z).trans (T.total_le (fun ζ => abs_le_of_sq_le_sq (by
    nlinarith [Averages.sq_norm_le (h.moment ζ), max_le (le_abs_self B) (abs_nonneg B), abs_nonneg B]) (by positivity)) (abs_nonneg ξ)
    (fun ζ n => (h.support (by simpa using n)).trans (le_abs_self _)) z)

end LieCells

namespace IsCurveOf
variable [Linear Z'] {q : Onto Z Z'} {Q : Class L} {C : FullCurve D Z'} (curve : IsCurveOf T q Q C)
include curve

theorem norm : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m, FineIn Q q j m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ m, FineIn Q q j m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε) fun n => ?_).imp
    fun _ h => ⟨h.1, h.2.mono fun _ h => h.2⟩
  obtain ⟨k, h⟩ := curve.fine ((n + 7) * 2)
  obtain ⟨K, h⟩ := h (k + 1) (by omega) (k + (n + 7)) (by omega)
  filter_upwards [h, eventually_cast_ge 100, eventually_log_ge (K * 7)] with j h big far m f
  obtain ⟨κ, h⟩ := h m f ∅ countable_empty
  have one : (1 : ℝ) ≤ j := by linarith
  have := log_nonneg one
  obtain ⟨a, near⟩ := mean_norm_sq T (N := j ^ 3) (b := j ^ k) (ε := ((j : ℝ) ^ (k + (n + 7)))⁻¹) (e := ((j : ℝ) ^ (n + 7))⁻¹) f.marked (fun t z => by
    grw [norm_avg_le T f.toIsMarking, Nat.abs_cast, abs_of_nonneg this, log_le_self j.cast_nonneg]; nlinarith [sq_nonneg (j : ℝ)])
    (one_le_pow₀ one) κ (by positivity) (by rw [pow_add _ k]; field_simp; rfl) (inv_le_one_of_one_le₀ (one_le_pow₀ one))
  refine ⟨a, fun t ξ l => ?_⟩
  obtain ⟨A, p, b, -, e, R, -⟩ := h t
  rw [pow_mul, ← inv_pow] at p
  refine (near p b e ?_).trans (by rw [pow_add]; field_simp; linarith)
  rw [R, ← pow_mul, ← log_le_iff_le_exp (by positivity), log_pow]; push_cast; nlinarith

end IsCurveOf
end FiniteCoverTheory
