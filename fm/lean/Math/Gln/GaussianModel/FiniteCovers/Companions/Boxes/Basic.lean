import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Defs
import Gln.GaussianModel.FiniteCovers.Rigidity.BlindCoherenceContinuity
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.NearlyAllPoints
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.SlidingMeans

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces most window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z}

theorem tendsto_root : Tendsto (fun n : ℕ => √n) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem nearly_of_most {Q : PrimePlace L → Prop} (h : ∀ᶠ ω in most D, Q ω) {ε : ℝ} (p : 0 < ε) : ∀ᶠ P in atTop, Nearly (window D 1 P) ε Q :=
  ((Integers.most_iff.2 h 1).eventually_le_const (ENNReal.ofReal_pos.2 p)).mono fun _ => (Nearly.iff_le p.le).2

theorem window_real_le (P) : (window D 1 P).real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using window_one_le D P)

theorem abs_pos_le {ζ : Z} (m : ζ ∈ unitBand Z 0) : |Z.pos ζ| ≤ 1 := abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩

variable (T) in
theorem mem_band_iff_log_mem_Ico (ω z) : T.θ ω * z⁻¹ ∈ unitBand Z 0 ↔ log ω.1 ∈ Ico (Z.pos z) (Z.pos z + 1) := by
  simp only [unitBand, mem_preimage, T.pos_θ_mul_inv, mem_Ico]; grind

variable (T) in
theorem ae_window_mem_band (z) : ∀ᵐ ω ∂window D 1 (Z.pos z), T.θ ω * z⁻¹ ∈ unitBand Z 0 := by
  rw [window_eq_restrict]
  exact (ae_restrict_mem (measurableSet_prime (log · ∈ Ico _ _))).mono fun _ => (mem_band_iff_log_mem_Ico ..).2

variable (T) in
theorem integral_unitLoads (z) (F : PrimePlace L → ℝ) :
    ∫ ω, (unitBand Z 0).indicator (fun _ => 1) (T.θ ω * z⁻¹) * F ω ∂weights D = ∫ ω, F ω ∂window D 1 (Z.pos z) := by
  classical
  rw [window_eq_restrict, ← integral_indicator (measurableSet_prime (log · ∈ Ico _ _))]
  simp only [indicator_apply, mem_band_iff_log_mem_Ico, ite_mul, one_mul, zero_mul, mem_ofPred]

theorem weigh_unitLoads (price z f) : T.weigh (unitLoads Z price) z f = ∫ ω, f () (T.θ ω * z⁻¹) ∂window D 1 (Z.pos z) := by
  simp [Frobenius.weigh, Frobenius.total, integral_unitLoads]

theorem gain_unitLoads (price m t z y) : T.gain (unitLoads Z price) m t z y =
    (∫ ω, response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m () (T.θ ω * z⁻¹)) y ∂window D 1 (Z.pos z)) -
      max 1 price * y.height.toReal / exp (Z.pos z - t) := by
  simp [Frobenius.gain, Frobenius.respond, integral_unitLoads]

theorem burden_unitLoads (price z) : T.burden (unitLoads Z price) z = (window D 1 (Z.pos z)).real univ := by
  simpa using weigh_unitLoads (T := T) price z fun _ _ => 1

namespace Box
variable {ℓ : ℕ} [Fact ℓ.Prime] (B : Box T ℓ) {price : ℝ} {N k n : ℕ} {τ : UnitAddCircle}

theorem val_act (w σ g) : B.val (B.act g *ᵥ w) σ = B.val w (σ * g) := by simp [val]

@[fun_prop] theorem continuous_val (w) : Continuous (B.val w) := by unfold val; fun_prop

theorem isOpen_level (k) : IsOpen (B.level k : Set GalQ) := by
  have : (B.level k : Set GalQ) = ⋂ i, ⋂ j, (B.act · i j) ⁻¹' Metric.closedBall ((1 : Matrix _ _ ℤ_[ℓ]) i j) ((ℓ : ℝ) ^ (-k : ℤ)) := by
    ext σ
    simp only [SetLike.mem_coe, Arithmetic.mem_level, ← Matrix.ext_iff, mem_iInter, mem_preimage, Metric.mem_closedBall, dist_eq_norm,
      PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
    rfl
  exact this ▸ isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ (zpow_pos Rigid.base_pos _).ne').preimage (B.act.continuous.matrix_elem i j)

instance : (B.level k).Normal := MonoidHom.normal_ker _

theorem shift_mul {u} (m : T.galois u ∈ B.level k) (i ζ) : B.shift k τ i (ζ * u) = B.shift k τ i ζ := by
  have : (PadicInt.toZModPow k).mapMatrix (B.act (T.galois u)) = 1 := m
  unfold shift
  rw [map_mul, map_mul, ← vecMul_vecMul, residue_vecMul, this, vecMul_one]

theorem continuous_shift (i u) : Continuous (B.shift k τ i · u) := IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun ζ => by
  have c : Continuous fun z => T.galois (ζ⁻¹ * z) := by fun_prop
  filter_upwards [((B.isOpen_level k).preimage c).mem_nhds (x := ζ) (by simp)] with z m
  rw [← B.shift_mul m i ζ, mul_inv_cancel_left]

theorem isShift (k τ) : Rigid.IsShift (B.shift k τ) :=
  ⟨fun _ _ => (B.continuous_shift ..).measurable, (B.adic k).digits ∪ (B.pushControl k).digits, fun _ _ u u' e => by
    rw [shift, shift, (B.adic k).dependsOn fun i m => e i (by simp_all), (B.pushControl k).dependsOn fun i m => e i (by simp_all)]⟩

theorem norm_marks_le (i ζ) : ‖B.shifted N k n τ i ζ‖ ≤ 1 := B.M.norm_marks_le ..

variable [NeZero N]

theorem constantMarks : ConstantMarks gauss4 (B.shifted N k n τ) := B.M.constantMarks _ _ (B.isShift ..)

theorem bddFlags_marks (i) : BddFlags (B.shifted N k n τ i) := B.constantMarks.bddFlags i

@[fun_prop] theorem bddFlags_shifted {α : Type*} [MeasurableSpace α] {z : α → Z} (i) (h : Measurable z) :
    BddFlags fun x => B.shifted N k n τ i (z x) := (B.bddFlags_marks i).comp h

@[fun_prop] theorem bddFlags_Y {α : Type*} [MeasurableSpace α] {z : α → Z} (h : Measurable z) : BddFlags fun x => B.Y price N k n (z x) :=
  T.bddFlags_mixed _ B.bddFlags_marks measurable_const h

theorem continuous_marks (i) : Continuous fun ζ => Sq.mk (B.shifted N k n τ i ζ) :=
  continuous_iff_continuousAt.2 fun _ => B.M.continuousAt_marks _ _ (B.isShift ..) fun _ => (B.continuous_shift ..).continuousAt

theorem weigh_norm_le (z) : T.weigh (unitLoads Z price) z (‖B.marks N k n · ·‖) ≤ 4 := by
  grw [T.weigh_le _ _ (B := 1) (fun i => (B.bddFlags_marks i).norm) fun _ _ _ _ => B.norm_marks_le .., burden_unitLoads, window_real_le, mul_one]

theorem norm_mixed_le (t z) : ‖T.mixed (unitLoads Z price) (B.marks N k n) t z‖ ≤ 4 := (T.norm_mixed_le _ B.bddFlags_marks t z).trans (B.weigh_norm_le z)

theorem norm_Y_le (z) : ‖B.Y price N k n z‖ ≤ 4 := B.norm_mixed_le 0 z

theorem mean_Y (z) : (B.Y price N k n z).mean = 0 := by simp [Y, T.mean_mixed _ B.bddFlags_marks, B.constantMarks.mean_eq]

theorem aut_Y (γ : Aut L) (z) : γ • B.Y price N k n z = T.mixed (unitLoads Z price) (fun i ζ => γ • B.marks N k n i ζ) 0 z :=
  (T.mixed_aut _ B.bddFlags_marks ..).symm

theorem d2_aut_le (γ : Aut L) (z) : d2 (γ • B.Y price N k n z) (B.Y price N k n z) ≤
    ∫ ω, d2 (γ • B.marks N k n () (T.θ ω * z⁻¹)) (B.marks N k n () (T.θ ω * z⁻¹)) ∂window D 1 (Z.pos z) := by
  rw [aut_Y]
  exact (T.d2_mixed_le _ (fun i => (B.bddFlags_marks i).aut γ) 0 z B.bddFlags_marks).trans_eq (weigh_unitLoads ..)

theorem Y_one (z) : B.Y 1 N k n z = T.avg ((unitBand Z 0).indicator (B.marks N k n ())) 0 z := by
  simpa [Y] using T.mixed_eq_avg (unitLoads Z 1) (m := B.marks N k n) (U := unitBand Z 0) 0 z (B.bddFlags_marks ()) rfl (by simp [funext_iff])

end Box
end FiniteCoverTheory.FrobeniusIntegralMatrices
