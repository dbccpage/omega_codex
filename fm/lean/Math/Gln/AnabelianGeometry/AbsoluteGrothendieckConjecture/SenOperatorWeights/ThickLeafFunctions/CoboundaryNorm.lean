import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem NLe_mul_of [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i)
    (hex : ∀ y z : Fin (m + 1) → CC, ex y * ex z = (ex (y + z) : PS m CC))
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {x y : LeafSeriesFractionField m CC} {K L : ℝ}
    (hx : NLe β r x K) (hy : NLe β r y L) : NLe β r (x * y) (K * L) := by
  obtain ⟨a, g, e, hg⟩ := hx
  obtain ⟨b, g', e', hg'⟩ := hy
  refine ⟨a + b, g * g', by rw [map_mul, ← e, ← e', pow_add]; ring, ?_⟩
  have := HLe_mul_of hr hex hβ hg hg'
  rwa [show K * r 0 ^ a * (L * r 0 ^ b) = K * L * r 0 ^ (a + b) by rw [pow_add]; ring] at this

theorem NLe_C_mul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) (c : CC) {x : LeafSeriesFractionField m CC} {K : ℝ}
    (hx : NLe β r x K) : NLe β r (ik (MvPowerSeries.C c) * x) (‖c‖ * K) := by
  obtain ⟨a, g, e, hg⟩ := hx
  refine ⟨a, MvPowerSeries.C c * g, by rw [map_mul, ← e]; ring, ?_⟩
  have := HLe_C_mul hr c hg
  rwa [← mul_assoc] at this

theorem NLe_sK_inv_mul (hr0 : 0 < r 0) {x : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe β r x K) :
    NLe β r ((sK m CC)⁻¹ * x) (K / r 0) := by
  obtain ⟨a, g, e, hg⟩ := hx
  refine ⟨a + 1, g, ?_, HLe_mono hg (le_of_eq ?_)⟩
  · rw [← e, pow_succ]
    calc (sK m CC)⁻¹ * x * (sK m CC ^ a * sK m CC) = x * sK m CC ^ a * ((sK m CC)⁻¹ * sK m CC) := by ring
      _ = x * sK m CC ^ a := by rw [inv_mul_cancel₀ fractionCoord_ne_zero, mul_one]
  · have := hr0.ne'
    rw [pow_succ]; field_simp

theorem NLe_sK_mul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {x : LeafSeriesFractionField m CC} {K : ℝ}
    (hx : NLe β r x K) : NLe β r (sK m CC * x) (r 0 * K) := by
  obtain ⟨a, g, e, hg⟩ := hx
  refine ⟨a, MvPowerSeries.X 0 * g, by rw [map_mul, ← e, ← fractionCoord_eq_algebraMap_X]; ring, ?_⟩
  have := HLe_X_mul hr 0 hg
  rwa [← mul_assoc] at this


variable {R f : ℕ} (L : LeafModule₂ p CC m h R f)

theorem classNormLe_mono (hr0 : 0 ≤ r 0) {ψ : Fin R → LeafSeriesFractionField m CC} {K K' : ℝ} (hψ : L.Bd r ψ K) (hK : K ≤ K') :
    L.Bd r ψ K' := fun i j => NLe_mono hr0 (hψ i j) hK

theorem Bd_zero_of (ψ : Fin R → LeafSeriesFractionField m CC) (hψ : ∀ i j, ψ i * L.dK j - ψ j * L.dK i = 0) (K : ℝ) :
    L.Bd r ψ K := fun i j => by rw [hψ i j]; exact NLe_zero

theorem bd_dK_coboundary (K : ℝ) : L.Bd r L.dK K := Bd_zero_of L _ (fun i j => by ring) K

theorem Bd_of_mem_W0 {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ L.W0) (K : ℝ) : L.Bd r ψ K := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hψ
  exact Bd_zero_of L _ (fun i j => by simp only [Pi.smul_apply, smul_eq_mul]; ring) K

theorem classNormLe_neg {ψ : Fin R → LeafSeriesFractionField m CC} {K : ℝ} (hψ : L.Bd r ψ K) : L.Bd r (-ψ) K := fun i j => by
  have := NLe_neg (hψ i j)
  rwa [show -(ψ i * L.dK j - ψ j * L.dK i) = (-ψ) i * L.dK j - (-ψ) j * L.dK i by
    simp only [Pi.neg_apply]; ring] at this

theorem classNormLe_add [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {ψ φ : Fin R → LeafSeriesFractionField m CC} {K K' : ℝ}
    (hψ : L.Bd r ψ K) (hφ : L.Bd r φ K') : L.Bd r (ψ + φ) (max K K') := fun i j => by
  have := NLe_add hr (hψ i j) (hφ i j)
  rwa [show ψ i * L.dK j - ψ j * L.dK i + (φ i * L.dK j - φ j * L.dK i) =
    (ψ + φ) i * L.dK j - (ψ + φ) j * L.dK i by simp only [Pi.add_apply]; ring] at this

theorem classNormLe_sub [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {ψ φ : Fin R → LeafSeriesFractionField m CC} {K K' : ℝ}
    (hψ : L.Bd r ψ K) (hφ : L.Bd r φ K') : L.Bd r (ψ - φ) (max K K') := by
  rw [sub_eq_add_neg]; exact classNormLe_add L hr hψ (classNormLe_neg L hφ)

theorem classNormLe_smul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i)
    (hex : ∀ y z : Fin (m + 1) → CC, ex y * ex z = (ex (y + z) : PS m CC))
    (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) {c : LeafSeriesFractionField m CC} {ψ : Fin R → LeafSeriesFractionField m CC} {K K' : ℝ}
    (hc : NLe L.β r c K') (hψ : L.Bd r ψ K) : L.Bd r (c • ψ) (K' * K) := fun i j => by
  have := NLe_mul_of hr hex hβ hc (hψ i j)
  rwa [show c * (ψ i * L.dK j - ψ j * L.dK i) = (c • ψ) i * L.dK j - (c • ψ) j * L.dK i by
    simp only [Pi.smul_apply, smul_eq_mul]; ring] at this

theorem Bd_add_W0 [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {ψ φ : Fin R → LeafSeriesFractionField m CC} {K : ℝ}
    (hψ : L.Bd r ψ K) (hφ : φ ∈ L.W0) : L.Bd r (ψ + φ) K := by
  have := classNormLe_add L hr hψ (Bd_of_mem_W0 L hφ K)
  rwa [max_self] at this

end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
