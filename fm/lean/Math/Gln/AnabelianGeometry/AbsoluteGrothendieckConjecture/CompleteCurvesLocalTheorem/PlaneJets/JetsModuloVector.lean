import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Jets.Span
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Jets PowerSeries Matrix
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel (wg)
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {k R : ℕ}

def jetVanishingModulo (k : ℕ) (c : Fin R → IteratedPowerSeries K) : Submodule (IteratedPowerSeries K) (Fin R → IteratedPowerSeries K) where
  carrier := {u | ∃ f : IteratedPowerSeries K, ∀ r, Deg k (u r - f * c r)}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun r => ?_⟩
    convert degreeVanishing_add_of_degreeVanishing (ha r) (hb r) using 1
    simp only [Pi.add_apply]; ring
  zero_mem' := ⟨0, fun r => by simpa using degreeVanishing_of_zero⟩
  smul_mem' := by
    rintro t x ⟨a, ha⟩
    refine ⟨t * a, fun r => ?_⟩
    convert degreeVanishing_mul_of_right t (ha r) using 1
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem mem_jetVanishingModulo_of_Deg {c u : Fin R → IteratedPowerSeries K} (h : ∀ r, Deg k (u r)) : u ∈ jetVanishingModulo k c := ⟨0, fun r => by simpa using h r⟩

theorem self_mem_jetVanishingModulo (c : Fin R → IteratedPowerSeries K) : c ∈ jetVanishingModulo k c := ⟨1, fun r => by simpa using degreeVanishing_of_zero⟩

theorem smul_mem_jetVanishingModulo_of_Deg {c : Fin R → IteratedPowerSeries K} {f : IteratedPowerSeries K} (h : Deg k f) (u : Fin R → IteratedPowerSeries K) : f • u ∈ jetVanishingModulo k c :=
  mem_jetVanishingModulo_of_Deg fun r => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact degreeVanishing_mul_of_right _ h

theorem Deg_wedge_of_mem_jetVanishingModulo {c u : Fin R → IteratedPowerSeries K} (h : u ∈ jetVanishingModulo k c) (q : Fin (R * R)) : Deg k (wg c u q) := by
  obtain ⟨f, hf⟩ := h
  convert degreeVanishing_add_of_degreeVanishing (degreeVanishing_mul_of_right (c q.modNat) (hf q.divNat)) (degreeVanishing_mul_of_right (-c q.divNat) (hf q.modNat)) using 1
  simp only [wg]; ring

theorem deg_dotProduct_of_mem_jetVanishingModulo {c dv u : Fin R → IteratedPowerSeries K} (hc : c ⬝ᵥ dv = 0) (h : u ∈ jetVanishingModulo k c) : Deg k (u ⬝ᵥ dv) := by
  obtain ⟨f, hf⟩ := h
  convert degreeVanishing_sum Finset.univ fun r _ => degreeVanishing_mul_of_right (dv r) (hf r) using 1
  have : ∑ r, dv r * (f * c r) = f * (c ⬝ᵥ dv) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, this, hc, mul_zero, sub_zero]
  exact dotProduct_comm _ _

def cjN (dv y : Fin R → IteratedPowerSeries K) (l : IteratedPowerSeries K) (v : Fin R → IteratedPowerSeries K) : Fin R → IteratedPowerSeries K := (v ⬝ᵥ dv) • y - l • v

theorem exists_jetOperator_iterate_formula (dv y : Fin R → IteratedPowerSeries K) (l : IteratedPowerSeries K) : ∃ g : ℕ → IteratedPowerSeries K, ∀ (v : Fin R → IteratedPowerSeries K) (i : ℕ),
    (cjN dv y l)^[i] v = (-l) ^ i • v + ((v ⬝ᵥ dv) * g i) • y ∧
      (cjN dv y l)^[i] v ⬝ᵥ dv = (y ⬝ᵥ dv - l) ^ i * (v ⬝ᵥ dv) := by
  refine ⟨fun i => Nat.rec 0 (fun i g => (y ⬝ᵥ dv - l) ^ i - l * g) i, fun v i => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', cjN, sub_dotProduct, smul_dotProduct, smul_dotProduct, ih.2]
    refine ⟨?_, by simp only [smul_eq_mul]; ring⟩
    rw [ih.1]
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem iterate_add_mem_jetVanishingModulo {c dv y v : Fin R → IteratedPowerSeries K} {l : IteratedPowerSeries K} (hc : c ⬝ᵥ dv = 0) {L : ℕ}
    (h : (cjN dv y l)^[L] v ∈ jetVanishingModulo k c) (i : ℕ) : (cjN dv y l)^[L + i] v ∈ jetVanishingModulo k c := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [← add_assoc, Function.iterate_succ_apply', cjN]
    exact sub_mem (smul_mem_jetVanishingModulo_of_Deg (deg_dotProduct_of_mem_jetVanishingModulo hc ih) _) (Submodule.smul_mem _ _ ih)

theorem deg_ex_mul_truncated_exp_sub_one (a t : K) {n : ℕ} (hn : k < n) :
    Deg k (ex 0 (a * t) * ∑ i ∈ Finset.range n, kC (t ^ i / (i.factorial : K)) * (-(kC a * C X) : IteratedPowerSeries K) ^ i - 1) := by
  have h1 : Deg k (∑ i ∈ Finset.range n, kC (t ^ i / (i.factorial : K)) * (-(kC a * C X) : IteratedPowerSeries K) ^ i -
      ex 0 (-(a * t))) := fun i j hij => by
    have e : ∀ m : ℕ, kC (t ^ m / (m.factorial : K)) * (-(kC a * C X) : IteratedPowerSeries K) ^ m =
        ((-(a * t)) ^ m / (m.factorial : K)) • ((X : IteratedPowerSeries K) ^ 0 * C (X : PowerSeries K) ^ m) := fun m => by
      rw [smul_eq_planeConst_mul, ← neg_mul, mul_pow, ← map_neg, ← map_pow, ← mul_assoc, ← map_mul, pow_zero, one_mul]
      congr 2
      rw [← neg_mul, mul_pow]; ring
    have : ∀ (s : Finset ℕ) (g : ℕ → IteratedPowerSeries K), co (∑ a ∈ s, g a) i j = ∑ a ∈ s, co (g a) i j := fun s g => by simp [co]
    simp only [planeCoeff_sub, e, this, planeCoeff_smul, planeCoeff_monomial, co_ex]
    rcases i with _ | i
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
    · simp
  convert degreeVanishing_mul_of_right (ex 0 (a * t)) h1 using 1
  rw [mul_sub, ← ex_add, add_zero, add_neg_cancel, ex_zero]

theorem isUnit_truncated_exp (t : K) {m : IteratedPowerSeries K} (hm : co m 0 0 = 0) (n : ℕ) :
    IsUnit (∑ i ∈ Finset.range (n + 1), kC (t ^ i / (i.factorial : K)) * m ^ i) := by
  have h0 : constantCoeff (constantCoeff m) = 0 := by simpa [co] using hm
  rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff, Finset.sum_range_succ']
  simp [h0, kC]

theorem exp_mem_jetVanishingModulo_key (k L : ℕ) {c dv : Fin R → IteratedPowerSeries K} (y : Fin R → IteratedPowerSeries K) (hc : c ⬝ᵥ dv = 0) (hd : ∀ r, co (dv r) 0 0 = 0)
    (a t : K) : ∃ Y : Fin R → IteratedPowerSeries K, ∀ (v sv : Fin R → IteratedPowerSeries K) (x : K), (cjN dv y (kC a * C X))^[L] v ∈ jetVanishingModulo k c →
      sv - ∑ i ∈ Finset.range L, kC (x * t ^ i / (i.factorial : K)) • (cjN dv y (kC a * C X))^[i] v ∈ jetVanishingModulo k c →
      (ex 0 (a * t) : IteratedPowerSeries K) • sv - (sv ⬝ᵥ dv) • Y - (kC x : IteratedPowerSeries K) • v ∈ jetVanishingModulo k c := by
  obtain ⟨g, hg⟩ := exists_jetOperator_iterate_formula dv y (kC a * C X)
  have hm : co (y ⬝ᵥ dv - kC a * C X) 0 0 = 0 := by
    have h0 : ∀ r, constantCoeff (constantCoeff (dv r)) = 0 := fun r => by simpa [co] using hd r
    simp [co, dotProduct, h0, kC]
  obtain ⟨e', he⟩ := (isUnit_truncated_exp t hm (L + k)).exists_right_inv
  have h3 := deg_ex_mul_truncated_exp_sub_one (k := k) a t (show k < L + k + 1 by omega)
  set G := ∑ i ∈ Finset.range (L + k + 1), kC (t ^ i / (i.factorial : K)) * g i with hG
  refine ⟨(ex 0 (a * t) * G * e') • y, fun v sv x h1 h2 => ?_⟩
  have h4 : sv - ∑ i ∈ Finset.range (L + (k + 1)),
      kC (x * t ^ i / (i.factorial : K)) • (cjN dv y (kC a * C X))^[i] v ∈ jetVanishingModulo k c := by
    rw [Finset.sum_range_add, ← sub_sub]
    exact sub_mem h2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (iterate_add_mem_jetVanishingModulo hc h1 i))
  have h5 := deg_dotProduct_of_mem_jetVanishingModulo hc h4
  rw [← add_assoc] at h4 h5
  simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, (hg v _).2, mul_div_assoc, map_mul, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum] at h5
  simp only [← mul_assoc, ← Finset.sum_mul] at h5
  simp only [(hg v _).1, mul_div_assoc, map_mul, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    mul_assoc, ← Finset.mul_sum, mul_left_comm _ (v ⬝ᵥ dv), ← hG] at h4
  convert sub_mem (add_mem (Submodule.smul_mem _ (ex 0 (a * t)) h4) (smul_mem_jetVanishingModulo_of_Deg (degreeVanishing_mul_of_right (kC x) h3) v))
    (smul_mem_jetVanishingModulo_of_Deg (degreeVanishing_mul_of_right (ex 0 (a * t) * G * e') h5) y) using 1
  funext r
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(ex 0 (a * t) * G * kC x * (v ⬝ᵥ dv) * y r)) * he

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
