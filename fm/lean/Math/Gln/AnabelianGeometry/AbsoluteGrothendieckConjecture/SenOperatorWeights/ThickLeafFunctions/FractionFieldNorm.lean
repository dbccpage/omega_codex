import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Products

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem gaussLe_one₂ (r : Fin (m + 1) → ℝ) : HasGaussNormLe r (1 : PS m CC) 1 := by
  simpa using gaussLe_C (r := r) (m := m) (1 : CC)

theorem Le_X_pow [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) (j : Fin (m + 1)) (k : ℕ) :
    HasGaussNormLe r (MvPowerSeries.X j ^ k : PS m CC) (r j ^ k) := by
  induction k with
  | zero => simpa using gaussLe_one₂ (CC := CC) r
  | succ k ih => rw [pow_succ, pow_succ]; exact gaussLe_mul hr ih (gaussLe_X hr j)

theorem HLe_Le_mul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {u f : PS m CC} {K L : ℝ}
    (hu : HasGaussNormLe r u L) (hf : HLe β r f K) : HLe β r (u * f) (L * K) := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  refine ⟨T, fun a => u * g a, ?_, fun a ha => gaussLe_mul hr hu (hg a ha)⟩
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

theorem HLe_X_mul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) (j : Fin (m + 1)) {f : PS m CC} {K : ℝ}
    (hf : HLe β r f K) : HLe β r (MvPowerSeries.X j * f) (r j * K) := HLe_Le_mul hr (gaussLe_X hr j) hf

theorem HLe_X_pow_mul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) (j : Fin (m + 1)) (k : ℕ)
    {f : PS m CC} {K : ℝ} (hf : HLe β r f K) : HLe β r (MvPowerSeries.X j ^ k * f) (r j ^ k * K) :=
  HLe_Le_mul hr (Le_X_pow hr j k) hf

theorem HLe_C_mul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) (c : CC) {f : PS m CC} {K : ℝ}
    (hf : HLe β r f K) : HLe β r (MvPowerSeries.C c * f) (‖c‖ * K) := HLe_Le_mul hr (gaussLe_C c) hf

theorem fractionCoord_eq_algebraMap_X : sK m CC = ik (MvPowerSeries.X 0 : PS m CC) := rfl

theorem mvPowerSeries_X_ne_zero₂ (j : Fin (m + 1)) : (MvPowerSeries.X j : PS m CC) ≠ 0 := by
  intro hX
  have := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) hX
  simp [MvPowerSeries.coeff_X] at this

theorem fractionCoord_ne_zero : sK m CC ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC))).mpr (mvPowerSeries_X_ne_zero₂ 0)

theorem NLe_of_HLe {g : PS m CC} {K : ℝ} (hg : HLe β r g K) : NLe β r (ik g) K :=
  ⟨0, g, by simp, by simpa using hg⟩

theorem NLe_zero {K : ℝ} : NLe β r (0 : LeafSeriesFractionField m CC) K := ⟨0, 0, by simp, HLe_zero⟩

theorem NLe_mono (hr0 : 0 ≤ r 0) {x : LeafSeriesFractionField m CC} {K K' : ℝ} (hx : NLe β r x K) (hK : K ≤ K') :
    NLe β r x K' := by
  obtain ⟨a, g, e, hg⟩ := hx
  exact ⟨a, g, e, HLe_mono hg (mul_le_mul_of_nonneg_right hK (pow_nonneg hr0 a))⟩

theorem NLe_neg {x : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe β r x K) : NLe β r (-x) K := by
  obtain ⟨a, g, e, hg⟩ := hx
  exact ⟨a, -g, by rw [map_neg, ← e]; ring, HLe_neg hg⟩

theorem NLe_shift [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {x : LeafSeriesFractionField m CC} {K : ℝ} {a : ℕ}
    {g : PS m CC} (e : x * sK m CC ^ a = ik g) (hg : HLe β r g (K * r 0 ^ a)) (c : ℕ) :
    x * sK m CC ^ (a + c) = ik (MvPowerSeries.X 0 ^ c * g) ∧
      HLe β r (MvPowerSeries.X 0 ^ c * g) (K * r 0 ^ (a + c)) := by
  refine ⟨by rw [map_mul, map_pow, ← e, ← fractionCoord_eq_algebraMap_X, pow_add]; ring, ?_⟩
  have := HLe_X_pow_mul hr 0 c hg
  rwa [show r 0 ^ c * (K * r 0 ^ a) = K * r 0 ^ (a + c) by rw [pow_add]; ring] at this

theorem NLe_add [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {x y : LeafSeriesFractionField m CC} {K L : ℝ}
    (hx : NLe β r x K) (hy : NLe β r y L) : NLe β r (x + y) (max K L) := by
  obtain ⟨a, g, e, hg⟩ := hx
  obtain ⟨b, g', e', hg'⟩ := hy
  obtain ⟨e1, h1⟩ := NLe_shift hr e hg b
  obtain ⟨e2, h2⟩ := NLe_shift hr e' hg' a
  refine ⟨a + b, MvPowerSeries.X 0 ^ b * g + MvPowerSeries.X 0 ^ a * g', ?_, ?_⟩
  · rw [map_add, ← e1, ← e2, add_comm b a]; ring
  · have k1 := HLe_mono h1 (mul_le_mul_of_nonneg_right (le_max_left K L) (pow_nonneg (hr 0) _))
    have k2 := HLe_mono h2 (mul_le_mul_of_nonneg_right (le_max_right K L) (pow_nonneg (hr 0) _))
    rw [add_comm b a] at k2
    have := HLe_add hr k1 k2
    rwa [max_self] at this

theorem NLe_sub [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {x y : LeafSeriesFractionField m CC} {K L : ℝ}
    (hx : NLe β r x K) (hy : NLe β r y L) : NLe β r (x - y) (max K L) := by
  rw [sub_eq_add_neg]; exact NLe_add hr hx (NLe_neg hy)
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
