import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.GeneratorProducts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.ChangeOfPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
section P
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem norm_le_of_hasSum_of_forall_norm_le (hu : IsUltrametricDist ℂ_[l]) {f : ℕ → ℂ_[l]} {s : ℂ_[l]} (h : HasSum f s) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ n, ‖f n‖ ≤ R) : ‖s‖ ≤ R := by
  have hfin : ∀ t : Finset ℕ, ‖∑ i ∈ t, f i‖ ≤ R := fun t =>
    Finset.sum_induction f (fun x => ‖x‖ ≤ R) (fun a b ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb))
      (by simpa using hR) (fun i _ => hf i)
  exact (isClosed_le continuous_norm continuous_const).mem_of_tendsto h (Eventually.of_forall hfin)

theorem laurent_eval_at_zero (x : K) (j : Fin (r + 1)) : L.ev x j 0 = L.co x j 0 := by
  unfold Lr.ev
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

theorem norm_eval_sub_coeff_zero_lt_one {x : K} (hx : ‖x‖ ≤ 1) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    ‖L.ev x j z - L.co x j 0‖ < 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_co_mul_pow_ev L x j hz)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, pow_zero, mul_one] at h
  refine lt_of_le_of_lt (norm_le_of_hasSum_of_forall_norm_le L.ul.1 h (norm_nonneg z) fun n => ?_) hz
  rw [norm_mul, norm_pow]
  calc ‖L.co x j ↑(n + 1)‖ * ‖z‖ ^ (n + 1) ≤ 1 * ‖z‖ ^ 1 :=
        mul_le_mul ((norm_co_le_norm L x j _).trans hx) (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega))
          (by positivity) zero_le_one
    _ = ‖z‖ := by simp

theorem laurent_eval_mul_of_polar_eq_zero (hL1 : L1) {x y : K} (hx : po (L.co x) = 0) (hy : po (L.co y) = 0) (j : Fin (r + 1)) {z : ℂ_[l]}
    (hz : ‖z‖ < 1) : L.ev (x * y) j z = L.ev x j z * L.ev y j z := ((hL1 r ℂ_[l] K L).2.2.1 x y j z hx hy hz).2

theorem laurent_eval_sub (x y : K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : L.ev (x - y) j z = L.ev x j z - L.ev y j z := by
  have := laurentEval_add L (x - y) y j hz
  rw [sub_add_cancel] at this
  rw [this]; ring

end P
section Q
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

theorem const_series_mem_B (s : ℂ_[l]) : C.c s ∈ C.B := by
  rw [(C.ft _).2.1]
  funext p
  show C.co (C.c s) p.1 (-(p.2 + 1)) = 0
  rw [C.cs, if_neg (by omega)]

theorem ev_satisfies_legendre_equation (hL1 : L1) {u v : K} (hu : u ∈ C.B) (hv : v ∈ C.B) {la : ℂ_[l]} (h : v ^ 2 = u * (u - 1) * (u - C.c la))
    (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    C.ev v j z ^ 2 = C.ev u j z * (C.ev u j z - 1) * (C.ev u j z - la) := by
  have hB : ∀ w ∈ C.B, po (C.co w) = 0 := fun w hw => (C.ft w).2.1.1 hw
  have h1 : C.ev (1 : K) j z = 1 := by rw [← map_one C.c]; exact laurentEval_const C.toLr 1 j z
  have : C.ev (v ^ 2) j z = C.ev (u * (u - 1) * (u - C.c la)) j z := by rw [h]
  rw [pow_two, laurent_eval_mul_of_polar_eq_zero C.toLr hL1 (hB v hv) (hB v hv) j hz,
    laurent_eval_mul_of_polar_eq_zero C.toLr hL1 (hB _ (mul_mem hu (sub_mem hu (one_mem _)))) (hB _ (sub_mem hu (const_series_mem_B C la))) j hz,
    laurent_eval_mul_of_polar_eq_zero C.toLr hL1 (hB u hu) (hB _ (sub_mem hu (one_mem _))) j hz,
    laurent_eval_sub C.toLr _ _ j hz, laurent_eval_sub C.toLr _ _ j hz, h1, laurentEval_const] at this
  rw [pow_two]; exact this

end Q
end PadicSections.G.LocalCurveModels.Q
