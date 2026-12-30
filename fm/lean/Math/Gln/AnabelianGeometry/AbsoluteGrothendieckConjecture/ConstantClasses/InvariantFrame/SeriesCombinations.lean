import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.CoefficientCocycle

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {m R : ℕ}

def ivC (e : Fin m → Fin R → IteratedPowerSeries K) (G : Matrix (Fin m) (Fin m) (PowerSeries K)) : Fin m → Fin R → IteratedPowerSeries K :=
  fun i => ∑ l, (C (G l i) : IteratedPowerSeries K) • e l

omit [CharZero K] in
theorem seriesCombination_mul (e : Fin m → Fin R → IteratedPowerSeries K) (G G' : Matrix (Fin m) (Fin m) (PowerSeries K)) :
    ivC (ivC e G) G' = ivC e (G * G') := by
  funext i
  simp only [ivC, Finset.smul_sum, smul_smul, Matrix.mul_apply, map_sum, Finset.sum_smul, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

omit [CharZero K] in
theorem seriesCombination_one (e : Fin m → Fin R → IteratedPowerSeries K) : ivC e 1 = e := by
  funext i
  simp only [ivC, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem Ep_finset_sum {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries K) : PlaneEulerOperator (∑ i ∈ s, f i) = ∑ i ∈ s, PlaneEulerOperator (f i) := by
  simp [PlaneEulerOperator, Finset.mul_sum]

theorem theta_smul_leibniz (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (a : IteratedPowerSeries K) (v : Fin R → IteratedPowerSeries K) (i : Fin R) :
    ThP T (a • v) i = PlaneEulerOperator a * v i + a * ThP T v i := by
  simp only [ThP, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, planeEulerOperator_mul]; ring

theorem isThetaEigenvector_planeExp_smul {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {x : K} {v : Fin R → IteratedPowerSeries K} (hv : IsThetaEigenvector T x v) (b c : K) :
    IsThetaEigenvector T (x + b) (ex b c • v) := by
  intro i
  rw [theta_smul_leibniz, hv i, eulerDerivation_ex, map_add, Pi.smul_apply, smul_eq_mul]; ring

theorem eig_C {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {x : K} {v : Fin R → IteratedPowerSeries K} (hv : IsThetaEigenvector T x v)
    (f : PowerSeries K) : IsThetaEigenvector T x ((C f : IteratedPowerSeries K) • v) := by
  intro i
  rw [theta_smul_leibniz, hv i, eulerDerivation_C, Pi.smul_apply, smul_eq_mul]; ring

theorem isThetaEigenvector_sum {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {x : K} {v : Fin m → Fin R → IteratedPowerSeries K}
    (hv : ∀ l, IsThetaEigenvector T x (v l)) : IsThetaEigenvector T x (∑ l, v l) := by
  intro i
  have := fun l => hv l i
  simp only [ThP] at this
  simp only [ThP, Matrix.mulVec_sum, Finset.sum_apply, Ep_finset_sum, ← Finset.sum_add_distrib, this, Finset.mul_sum]

theorem planeDifferential_smul {B : Type} (β γ : B → K) (δ : Fin R → B) (a : IteratedPowerSeries K) (v : Fin R → IteratedPowerSeries K) :
    dP β γ δ (a • v) = a * dP β γ δ v := by
  simp [dP, Finset.mul_sum, mul_assoc]

theorem planeDifferential_sum {B : Type} (β γ : B → K) (δ : Fin R → B) (v : Fin m → Fin R → IteratedPowerSeries K) :
    dP β γ δ (∑ l, v l) = ∑ l, dP β γ δ (v l) := by
  simp only [dP, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

omit [CharZero K] in
theorem b_left (Bm : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (a : Fin m → IteratedPowerSeries K) (v : Fin m → Fin R → IteratedPowerSeries K)
    (w : Fin R → IteratedPowerSeries K) : bP Bm (∑ l, a l • v l) w = ∑ l, a l * bP Bm (v l) w := by
  simp [bP, sum_dotProduct]

omit [CharZero K] in
theorem b_right (Bm : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (a : Fin m → IteratedPowerSeries K) (v : Fin m → Fin R → IteratedPowerSeries K)
    (w : Fin R → IteratedPowerSeries K) : bP Bm w (∑ l, a l • v l) = ∑ l, io2 (a l) * bP Bm w (v l) := by
  have e : (fun r => io2 ((∑ l, a l • v l) r)) = ∑ l, io2 (a l) • fun r => io2 (v l r) := by
    funext r; simp
  simp only [bP, e, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem seriesCombinations_rescale_C {A : Type} [CommRing A] (a x : A) : rescale a (C x : PowerSeries A) = C x := by
  ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]

omit [CharZero K] in
theorem io2_C (f : PowerSeries K) : io2 (C f : IteratedPowerSeries K) = C (rescale (-1 : K) f) := by
  simp [io2, seriesCombinations_rescale_C]

omit [CharZero K] in
theorem coeffMapRescale_C (σ : K →+* K) (c : K) (f : PowerSeries K) :
    coeffMapRescale σ c (C f : IteratedPowerSeries K) = C (PowerSeries.map σ f) := by
  simp [coeffMapRescale, seriesCombinations_rescale_C]

omit [CharZero K] in
theorem coeffMapRescale_X (σ : K →+* K) (c : K) : coeffMapRescale σ c (X : IteratedPowerSeries K) = kC c * X := by
  simp [coeffMapRescale, kC, rescale_X]

theorem planeExp_zero_left (c : K) : ex 0 c = (C (es c) : IteratedPowerSeries K) := by
  ext i : 1
  rw [ex, coeff_mk, coeff_C]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem seriesCombinations_map_es (σ : K →+* K) (c : K) : PowerSeries.map σ (es c) = es (σ c) := by
  ext n; simp [es, coeff_rescale, coeff_exp]

end
end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
