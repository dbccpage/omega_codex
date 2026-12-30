import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.Cells
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.LiouvilleHeights
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.SubmodularFunctions

noncomputable section
namespace FiniteCoverTheory.Plane.Band.Crossing
open Cost
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {B : P.Band} (X : B.Crossing) (g g' : Nat.Primes → P.Gates) (h : P.Gates)
  (N M : B.J) (Y : B.BandFlag) {t η : ℝ}

def spill : ℝ := X.mean fun p => X.span p (g p • N).1 N.1 - rk N

def crossingFlagDefectLeak : ℝ := ∫ t, X.spill g (Y t)

def ratio : ℝ := mass B.ψ / mass X.β

theorem ratio_pos : 0 < X.ratio := div_pos B.pos X.mass_mem.1

theorem dist_div_corank_eq_ratio_mul : dist N.1 M.1 / cork X.K = X.ratio * dist N M := by
  have := X.w_pos
  rw [← Jets.corank_mul_dist, B.fibred.jetCorank_eq_mass_div₂, jetCorank_eq_mass_div, ratio]; field_simp

theorem spill_one : X.spill 1 N = X.mean fun p => X.share p N.1 - rk N := by simp [spill]
@[simp] theorem spill_top : X.spill g ⊤ = 0 := by simp [spill]

@[simp] theorem spill_bot : X.spill g ⊥ = 0 :=
  (X.mean_congr fun p m => by simpa [rk_bot] using X.share_K m).trans X.mean_zero

theorem abs_spill_sub_le : |X.spill g N - X.spill g M| ≤ (2 * X.ratio + 1) * dist N M := by
  suffices ∀ N M, X.spill g N - X.spill g M ≤ (2 * X.ratio + 1) * dist N M from abs_sub_le_iff.2 ⟨this .., dist_comm N M ▸ this ..⟩
  intro N M; rw [spill, spill, ← mean_sub]
  refine X.mean_le (by have := X.ratio_pos; positivity) fun p m => ?_
  have := le_of_abs_le (X.abs_span_sub_le (g p • N).1 N.1 m (g p • M).1 M.1)
  rw [add_div, dist_div_corank_eq_ratio_mul, dist_div_corank_eq_ratio_mul, dist_eq_rk (g p • N), ← smul_sup, ← smul_inf, rk_smul, rk_smul, ← dist_eq_rk] at this
  linarith [(abs_le.1 (abs_rk_sub_le N M)).1]

theorem continuous_spill : Continuous (X.spill g) := (LipschitzWith.of_dist_le' (X.abs_spill_sub_le g)).continuous

theorem abs_spill_le (t) : |X.spill g N| ≤ (2 * X.ratio + 1) * dist N ((0 : B.BandFlag) t) := by
  refine le_trans ?_ (X.abs_spill_sub_le g ..); rw [GaussianFoundations.Flag.zero_apply]; split <;> simp

theorem integrates_spill : Integrates (fun t => X.spill g (Y t)) (X.crossingFlagDefectLeak g Y) :=
  ⟨((integrates_dist Y 0).mul _).1.mono' (measurable_step (X.continuous_spill g) Y).aestronglyMeasurable (.of_forall fun t => X.abs_spill_le g _ t), rfl⟩

variable {g g' Y} in
theorem crossingFlagDefectLeak_congr (e : ∀ p ∈ X.S, g p • Y = g' p • Y) : X.crossingFlagDefectLeak g Y = X.crossingFlagDefectLeak g' Y :=
  integral_congr_ae (.of_forall fun t => X.mean_congr fun p m => by rw [← gate_smul_apply, e p m, gate_smul_apply])

theorem defect_leak_one_mem_Icc_le : X.crossingFlagDefectLeak 1 Y ≤ X.crossingFlagDefectLeak g Y := (X.integrates_spill ..).le (X.integrates_spill ..) fun t =>
  X.mean_mono fun p m => by simpa [beyond] using X.beyond_nonneg (g p • Y t).1 (Y t).1 m

theorem crossingFlagDefectLeak_inv : X.crossingFlagDefectLeak g⁻¹ Y = X.crossingFlagDefectLeak g Y :=
  integral_congr_ae (.of_forall fun t => X.mean_congr fun p m => by rw [← X.span_gate_smul m (g p), span_comm]; simp)

theorem crossingFlagDefectLeak_mul_add_one_le : X.crossingFlagDefectLeak (g * g') Y + X.crossingFlagDefectLeak 1 Y ≤ X.crossingFlagDefectLeak g Y + X.crossingFlagDefectLeak g' Y := by
  have i g := X.integrates_spill g Y
  refine ((i _).add (i _)).le ((i _).add (i _)) fun t => ?_
  simp only [spill, ← X.mean_add]; refine X.mean_mono fun p m => ?_
  have := X.beyond_triangle (g p • g' p • Y t).1 (g p • Y t).1 (Y t).1 m
  rw [X.beyond_gate_smul m] at this
  simp only [beyond, Pi.mul_apply, Pi.one_apply, one_smul, mul_smul, span_self] at this ⊢; linarith

theorem spill_gate_smul_eq_conj : X.spill g (h • N) = X.spill (fun p => h⁻¹ * g p * h) N :=
  X.mean_congr fun p m => by rw [← X.span_gate_smul m h⁻¹]; simp only [mul_smul, inv_smul_smul, rk_smul]

@[simp] theorem spill_one_gate_smul : X.spill 1 (h • N) = X.spill 1 N := by rw [spill_gate_smul_eq_conj]; simp only [Pi.one_apply, mul_one, inv_mul_cancel]; rfl

theorem crossingFlagDefectLeak_gate_eq_conj : X.crossingFlagDefectLeak g (h • Y) = X.crossingFlagDefectLeak (fun p => h⁻¹ * g p * h) Y := by simp only [crossingFlagDefectLeak, gate_smul_apply, spill_gate_smul_eq_conj]

theorem crossingFlagDefectLeak_const_smul (p : 0 ≤ t) : X.crossingFlagDefectLeak g (t • Y) = t * X.crossingFlagDefectLeak g Y := by
  rcases p.eq_or_lt with rfl | p
  · simp [crossingFlagDefectLeak, GaussianFoundations.Flag.zero_apply, apply_ite (X.spill g)]
  · simp only [crossingFlagDefectLeak, GaussianFoundations.Flag.smul_apply Y p]; rw [Measure.integral_comp_div fun t => X.spill g (Y t), abs_of_pos p, smul_eq_mul]

variable {g Y} in
theorem defect_le_of_displacement_leak (n : 0 ≤ η) (l : ∀ p ∈ X.S, moves (g p) Y ≤ η) : X.crossingFlagDefectLeak g Y ≤ X.crossingFlagDefectLeak 1 Y + X.ratio * η := by
  have i : Integrates (fun t => X.mean fun p => dist (g p • Y t) (Y t)) (X.mean fun p => moves (g p) Y) :=
    ((Integrates.sum X.S fun p => (integrates_dist (g p • Y) Y).mul (X.Δ p)).mul X.deg⁻¹).congr (fun _ => inv_mul_eq_div ..) (inv_mul_eq_div ..)
  have := X.ratio_pos
  grw [← X.mean_le n l]; refine (X.integrates_spill ..).le ((X.integrates_spill ..).add (i.mul _)) fun t => ?_
  simp only [spill, ← X.mean_mul, ← X.mean_add]; refine X.mean_mono fun p m => ?_
  have := le_of_abs_le (X.abs_span_sub_le (g p • Y t).1 (Y t).1 m (Y t).1 (Y t).1)
  rw [dist_self, add_zero, dist_div_corank_eq_ratio_mul] at this
  simp only [Pi.one_apply, one_smul]; linarith

variable {N M} (n : Bdl N.1) (m : Bdl M.1)
include n m

theorem spill_inf_add_sup : X.len * (X.spill g (N ⊓ M) + X.spill g (N ⊔ M) - X.spill g N - X.spill g M) ≤
    2 * (ht N.1 + ht M.1 - ht (N.1 ⊓ M.1) - ht (N.1 ⊔ M.1)) := by
  grw [← X.liouville n m]; rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ X.len_nonneg
  simp only [spill, ← X.mean_mul, ← X.mean_add, ← X.mean_sub]; refine X.mean_mono fun p k => ?_
  have := X.span_inf_add_sup (g p • N).1 N.1 k (g p • M).1 M.1
  rw [← Jets.val_sup (g p • N), ← Jets.val_inf (g p • N), ← smul_sup, ← smul_inf, X.span_gate_smul k, X.share_gate_smul k] at this
  simp only [Jets.val_sup, Jets.val_inf] at this ⊢; linarith [rk_sup_add_inf N M]

theorem spill_one_inf_add_sup : X.len * (X.spill 1 (N ⊓ M) + X.spill 1 (N ⊔ M) - X.spill 1 N - X.spill 1 M) ≤
    ht N.1 + ht M.1 - ht (N.1 ⊓ M.1) - ht (N.1 ⊔ M.1) := by
  refine (mul_le_mul_of_nonneg_left ?_ X.len_nonneg).trans (X.liouville n m)
  simp only [spill_one, ← X.mean_add, ← X.mean_sub]; refine X.mean_mono fun p k => ?_
  have := X.span_inf_add_sup N.1 ⊥ k M.1 ⊥
  simp only [Jets.val_sup, Jets.val_inf, inf_idem, sup_idem, span_bot, share_bot] at this ⊢; linarith [rk_sup_add_inf N M]

end FiniteCoverTheory.Plane.Band.Crossing
