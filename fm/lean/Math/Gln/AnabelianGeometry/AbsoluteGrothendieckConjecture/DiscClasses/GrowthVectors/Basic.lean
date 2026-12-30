import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.PolynomialBounds

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

structure growthVectorHypotheses (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (μ : ℝ) : Prop where
  hr : ∀ i, 0 ≤ r i
  hr0 : 0 < r 0
  hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b
  hμ : 0 < μ
  n1 : ∀ (P : Polynomial CC), ∀ ψ ∈ L.W1, L.pol P ψ ∈ L.W1
  n0 : ∀ (P : Polynomial CC), ∀ ψ ∈ L.W0, L.pol P ψ ∈ L.W0
  le01 : L.W0 ≤ L.W1
  sep : ∀ ψ, (∀ ε : ℝ, 0 < ε → L.Bd r ψ ε) → ψ ∈ L.W0
  m1 : ∀ (γ : CC) (v : Fin R → LeafSeriesFractionField m CC) (K : ℝ), 0 ≤ K → GrK L r μ γ v K →
    ∀ (a : Fin (m + 1) → Fin h → ℤ_[p]) (g : PS m CC) (K' : ℝ) (B : ℕ), HasGaussNormLe r g K' →
      GrK L r μ (γ + L.β 0 (a 0)) (((sK m CC)⁻¹ ^ B * ik (br L.β a * g)) • v) (K' / r 0 ^ B * K)
  m2 : ∀ (γ : CC) (v : Fin R → LeafSeriesFractionField m CC) (K : ℝ), 0 ≤ K → GrK L r μ γ v K →
    ∀ γ', ‖γ' - γ‖ ≤ μ → GrK L r μ γ' v K
  m4 : ∀ (γ : CC) (v : Fin R → LeafSeriesFractionField m CC) (K : ℝ), 0 ≤ K → GrK L r μ γ v K →
    ∀ (P : Polynomial CC) (B0 : ℝ), PLe {γ} μ P B0 → GrK L r μ γ (L.pol P v) (B0 * K)
  ru2 : ∀ (Γ : Finset CC) (P : Polynomial CC), ∃ B : ℝ, 0 ≤ B ∧ PLe Γ μ P B
  ru4 : ∀ (Γ Γ' : Finset CC) (ε : ℝ), (∀ γ ∈ Γ, ∀ γ' ∈ Γ', μ < ‖γ - γ'‖) → 0 < ε →
    ∃ P : Polynomial CC, PLe Γ μ (P - 1) ε ∧ PLe Γ' μ P ε

variable {L} {μ : ℝ}

theorem growthVectorBound_mono (H : growthVectorHypotheses L r μ) {γ : CC} {v : Fin R → LeafSeriesFractionField m CC} {K K' : ℝ} (hv : GrK L r μ γ v K)
    (hK : K ≤ K') : GrK L r μ γ v K' :=
  ⟨hv.1, fun k => classNormLe_mono L H.hr0.le (hv.2 k) (mul_le_mul_of_nonneg_right hK (pow_nonneg H.hμ.le k))⟩

theorem th_Gr_iff (H : growthVectorHypotheses L r μ) {γ : CC} {v : Fin R → LeafSeriesFractionField m CC} :
    v ∈ L.GrowthSpace r μ γ ↔ ∃ K, 0 ≤ K ∧ GrK L r μ γ v K :=
  ⟨fun ⟨h1, K, hK⟩ => ⟨max K 0, le_max_right _ _, growthVectorBound_mono H ⟨h1, hK⟩ (le_max_left _ _)⟩,
    fun ⟨K, _, hK⟩ => ⟨hK.1, K, hK.2⟩⟩

theorem growthVectorBound_add (H : growthVectorHypotheses L r μ) {γ : CC} {v v' : Fin R → LeafSeriesFractionField m CC} {K : ℝ} (hv : GrK L r μ γ v K)
    (hv' : GrK L r μ γ v' K) : GrK L r μ γ (v + v') K :=
  ⟨L.W1.add_mem hv.1 hv'.1, fun k => by
    rw [pol_add_right]
    have := classNormLe_add L H.hr (hv.2 k) (hv'.2 k)
    rwa [max_self] at this⟩

theorem growthVectorBound_neg {γ : CC} {v : Fin R → LeafSeriesFractionField m CC} {K : ℝ} (hv : GrK L r μ γ v K) : GrK L r μ γ (-v) K :=
  ⟨L.W1.neg_mem hv.1, fun k => by rw [pol_neg_right]; exact classNormLe_neg L (hv.2 k)⟩

theorem growthVectorBound_of_mem_W0 (H : growthVectorHypotheses L r μ) (γ : CC) {v : Fin R → LeafSeriesFractionField m CC} (hv : v ∈ L.W0) (K : ℝ) : GrK L r μ γ v K :=
  ⟨H.le01 hv, fun _ => Bd_of_mem_W0 L (H.n0 _ v hv) _⟩

theorem bounded_of_growthVectorBound {γ : CC} {v : Fin R → LeafSeriesFractionField m CC} {K : ℝ} (hv : GrK L r μ γ v K) : L.Bd r v K := by
  simpa only [pow_zero, connectionPolynomial_one, mul_one] using hv.2 0

theorem isCocycleWithLocalizedMinors_of_growthVector {γ : CC} {v : Fin R → LeafSeriesFractionField m CC} (hv : v ∈ L.GrowthSpace r μ γ) : IsCocycleWithLocalizedMinors L r v :=
  ⟨hv.1, hv.2.elim fun K hK => ⟨K, bounded_of_growthVectorBound (μ := μ) (γ := γ) ⟨hv.1, hK⟩⟩⟩

theorem norm_add_le_of_norm_le_of_norm_le {x y : CC} (hx : ‖x‖ ≤ μ) (hy : ‖y‖ ≤ μ) : ‖x + y‖ ≤ μ :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem th_β_neg (H : growthVectorHypotheses L r μ) (a : Fin h → ℤ_[p]) : L.β 0 (-a) = -L.β 0 a := by
  have := H.hβ 0 (-a) a
  rw [neg_add_cancel, additiveForm_apply_zero H.hβ] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem th_Near_of (H : growthVectorHypotheses L r μ) {x y : CC} (hxy : ‖y - x‖ ≤ μ) : Near (L.β 0) μ x y :=
  ⟨0, by rwa [additiveForm_apply_zero H.hβ, sub_zero]⟩

theorem th_Near_refl (H : growthVectorHypotheses L r μ) (x : CC) : Near (L.β 0) μ x x :=
  th_Near_of H (by simpa using H.hμ.le)

theorem th_Near_symm (H : growthVectorHypotheses L r μ) {x y : CC} (hxy : Near (L.β 0) μ x y) : Near (L.β 0) μ y x := by
  obtain ⟨a, ha⟩ := hxy
  refine ⟨-a, ?_⟩
  rwa [th_β_neg H, show x - y - -L.β 0 a = -(y - x - L.β 0 a) by ring, norm_neg]

theorem th_Near_trans (H : growthVectorHypotheses L r μ) {x y z : CC} (hxy : Near (L.β 0) μ x y) (hyz : Near (L.β 0) μ y z) :
    Near (L.β 0) μ x z := by
  obtain ⟨a, ha⟩ := hxy
  obtain ⟨b, hb⟩ := hyz
  refine ⟨a + b, ?_⟩
  rw [H.hβ, show z - x - (L.β 0 a + L.β 0 b) = (y - x - L.β 0 a) + (z - y - L.β 0 b) by ring]
  exact norm_add_le_of_norm_le_of_norm_le ha hb

theorem th_Near_shift (H : growthVectorHypotheses L r μ) (y : CC) (a : Fin h → ℤ_[p]) : Near (L.β 0) μ y (y + L.β 0 a) :=
  ⟨a, by simpa using H.hμ.le⟩

theorem th_far (H : growthVectorHypotheses L r μ) {x y y' : CC} (hy : Near (L.β 0) μ x y) (hy' : ¬ Near (L.β 0) μ x y') :
    μ < ‖y - y'‖ :=
  lt_of_not_ge fun hle => hy' (th_Near_trans H hy (th_Near_of H (by rwa [norm_sub_rev])))

theorem th_pieces (hr0 : 0 < r 0) {c : LeafSeriesFractionField m CC} {K : ℝ} (hc : NLe L.β r c K) :
    ∃ (B : ℕ) (T : Finset (Fin (m + 1) → Fin h → ℤ_[p])) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
      c = ∑ a ∈ T, (sK m CC)⁻¹ ^ B * ik (br L.β a * g a) ∧ ∀ a ∈ T, HasGaussNormLe r (g a) (K * r 0 ^ B) := by
  obtain ⟨B, g0, e, T, g, eg, hg⟩ := hc
  refine ⟨B, T, g, ?_, hg⟩
  rw [← Finset.mul_sum, ← map_sum, ← eg, ← e, mul_comm c, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ sK_ne,
    one_pow, one_mul]

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
