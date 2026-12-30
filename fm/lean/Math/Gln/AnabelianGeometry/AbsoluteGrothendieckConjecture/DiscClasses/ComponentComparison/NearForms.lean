import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentComparison.Approximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.SemilinearBounded

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {m h : ℕ} {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])} {θ Λ : ℝ}

structure nearFormsWithConstants (β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (θ Λ : ℝ) : Prop extends commonRepresentativeSystem β β1 r Ξ where
  h0 : 0 ≤ θ
  h1 : θ < 1
  hn : ∀ i a, r i * ‖β1 i a - β i a‖ ≤ θ * expConvergenceRadius p
  hn' : ∀ i a, r i * ‖β1 i a - β i a‖ ≤ θ * Λ
  l1 : 1 ≤ Λ
  lr : (r 0)⁻¹ ≤ Λ
  b0 : ∀ i a, ‖β i a‖ * r i ≤ Λ
  b1 : ∀ i a, ‖β1 i a‖ * r i ≤ Λ

def isBoundedWithImageNear (β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (θ : ℝ) (x y : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  0 ≤ K ∧ NLe β1 r x K ∧ isComponentImageWithin β β1 r Ξ x y (θ * K)

variable (T : nearFormsWithConstants β β1 r Ξ θ Λ) {x y x' y' : LeafSeriesFractionField m CC} {K : ℝ}
include T

theorem nearForms_self (hK : 0 ≤ K) (hx : NLe β1 r x K) : isBoundedWithImageNear β β1 r Ξ θ x (componentTransferMap β β1 r Ξ x) K :=
  ⟨hK, hx, _, i_spec T.tocommonRepresentativeSystem ⟨K, hx⟩, by rw [sub_self]; exact NLe_zero⟩

theorem nearForms_norm_sub_le (hx : isBoundedWithImageNear β β1 r Ξ θ x y K) : NLe β r (componentTransferMap β β1 r Ξ x - y) (θ * K) := by
  obtain ⟨-, -, z, a, b⟩ := hx
  rwa [componentTransferMap_eq_of_hasSameComponents T.tocommonRepresentativeSystem a]

theorem nearForms_mono (hx : isBoundedWithImageNear β β1 r Ξ θ x y K) {K' : ℝ} (hK : K ≤ K') : isBoundedWithImageNear β β1 r Ξ θ x y K' := by
  obtain ⟨a, b, z, c, d⟩ := hx
  exact ⟨a.trans hK, NLe_mono (T.hr 0) b hK, z, c, NLe_mono (T.hr 0) d (mul_le_mul_of_nonneg_left hK T.h0)⟩

theorem nearForms_pow_mul_bound (hx : isBoundedWithImageNear β β1 r Ξ θ x y K) (n : ℕ) : isBoundedWithImageNear β β1 r Ξ θ x y (Λ ^ n * K) :=
  nearForms_mono T hx (le_mul_of_one_le_left hx.1 (one_le_pow₀ T.l1))

theorem nearForms_sub (hx : isBoundedWithImageNear β β1 r Ξ θ x y K) (hx' : isBoundedWithImageNear β β1 r Ξ θ x' y' K) :
    isBoundedWithImageNear β β1 r Ξ θ (x - x') (y - y') K := by
  obtain ⟨a', b', z, c, d⟩ := hx'
  refine ⟨a', by simpa using NLe_sub T.hr hx.2.1 b', ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact isComponentImageWithin_add T.hr hx.2.2 ⟨-z, sameComponents_neg T.hr c, by rw [← neg_sub']; exact NLe_neg d⟩

theorem nearForms_sum {ι : Type} (S : Finset ι) (u v : ι → LeafSeriesFractionField m CC) (hK : 0 ≤ K)
    (hx : ∀ t ∈ S, isBoundedWithImageNear β β1 r Ξ θ (u t) (v t) K) : isBoundedWithImageNear β β1 r Ξ θ (∑ t ∈ S, u t) (∑ t ∈ S, v t) K :=
  ⟨hK, NLe_sum T.hr _ _ fun t ht => (hx t ht).2.1, isComponentImageWithin_sum T.hr _ _ _ fun t ht => (hx t ht).2.2⟩

theorem nearForms_mul {K0 ε : ℝ} (hK : K0 ≤ Λ) (hε : ε ≤ θ * Λ) {f0 f1 : PS m CC} (hf : HasNearComponents β β1 r K0 ε f0 f1)
    (hx : isBoundedWithImageNear β β1 r Ξ θ x y K) : isBoundedWithImageNear β β1 r Ξ θ (ik f1 * x) (ik f0 * y) (Λ * K) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans T.l1
  obtain ⟨a1, a2, a3⟩ := isComponentImageWithin_mul_of_near T.tocommonRepresentativeSystem T.h0 T.h1 T.hn hK hε hΛ hf
  obtain ⟨a, b, z, c, d⟩ := hx
  refine ⟨mul_nonneg hΛ a, NLe_mul T.hr T.rg1.add a2 b, Ap_err T.hr (a3 x z K a c b) ?_⟩
  rw [← mul_sub, mul_left_comm]
  exact NLe_mul T.hr T.rg0.add a1 d

theorem nearForms_inv_s_mul (hx : isBoundedWithImageNear β β1 r Ξ θ x y K) :
    isBoundedWithImageNear β β1 r Ξ θ ((sK m CC)⁻¹ * x) ((sK m CC)⁻¹ * y) (Λ * K) := by
  obtain ⟨a, b, z, c, d⟩ := hx
  have hr := (T.rg0.gen 0).1
  refine nearForms_mono T (K := K / r 0) ⟨by positivity, NLe_sK_inv_mul hr b, _, sameComponents_inv_s_mul c, ?_⟩ ?_
  · rw [← mul_sub, ← mul_div_assoc]
    exact NLe_sK_inv_mul hr d
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right T.lr a

theorem nearForms_euler {w : Fin (m + 1) → ℤ} (hw : w 0 = 1) (hx : isBoundedWithImageNear β β1 r Ξ θ x y K) :
    isBoundedWithImageNear β β1 r Ξ θ (EulerDerivationFractionField w x) (EulerDerivationFractionField w y) (Λ * K) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans T.l1
  obtain ⟨a, b, z, c, d⟩ := hx
  have hb : ∀ γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, (∀ i a, ‖γ i a‖ * r i ≤ Λ) →
      ∀ i a, ‖(w i : CC) * γ i a‖ * r i ≤ Λ := fun γ hγ i a => by
    rw [norm_mul, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (T.hr i))
      (IsUltrametricDist.norm_intCast_le_one CC _)).trans (hγ i a)
  refine ⟨mul_nonneg hΛ a, by simpa only [max_eq_left T.l1] using nle_fractionEuler_max_mul T.hr w hw (hb _ T.b1) a b,
    Ap_err T.hr (approx_euler_of_sameComponents T.tocommonRepresentativeSystem T.hn' (mul_nonneg T.h0 hΛ) hw a c b) ?_⟩
  rw [← fractionEuler_sub, mul_left_comm]
  simpa only [max_eq_left T.l1] using nle_fractionEuler_max_mul T.hr w hw (hb _ T.b0) (mul_nonneg T.h0 a) d

variable {R f : ℕ} {L0 L1 : LeafModule₂ p CC m h R f} {hh0 hh1 : Fin R → PS m CC} {U0 U1 : Fin f → Fin R → PS m CC}
  {K0 ε : ℝ} (hK : K0 ≤ Λ) (hε : ε ≤ θ * Λ) {ψ φ : Fin R → LeafSeriesFractionField m CC} (hψ : ∀ i, isBoundedWithImageNear β β1 r Ξ θ (ψ i) (φ i) K)
include hK hε hψ

theorem isBoundedWithImageNear_normalRepresentative (hd : ∀ i, HasNearComponents β β1 r K0 ε (L0.d i) (L1.d i) ∧ HasNearComponents β β1 r K0 ε (hh0 i) (hh1 i)) (j : Fin R) :
    isBoundedWithImageNear β β1 r Ξ θ (nr L1 hh1 ψ j) (nr L0 hh0 φ j) (Λ ^ 3 * K) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans T.l1
  have h0 := (hψ j).1
  rw [show Λ ^ 3 * K = Λ * (Λ * (Λ * K)) by ring]
  refine nearForms_inv_s_mul T (nearForms_sum T _ _ _ (by positivity) fun i _ => nearForms_mul T hK hε (hd i).2 ?_)
  unfold mn
  rw [mul_comm (ψ j), mul_comm (ψ i), mul_comm (φ j), mul_comm (φ i)]
  exact nearForms_sub T (nearForms_mul T hK hε (hd i).1 (hψ j)) (nearForms_mul T hK hε (hd j).1 (hψ i))

theorem nearForms_pj (hρ : ∀ k i, HasNearComponents β β1 r K0 ε (L0.ρ k i) (L1.ρ k i) ∧ HasNearComponents β β1 r K0 ε (U0 k i) (U1 k i)) (j : Fin R) :
    isBoundedWithImageNear β β1 r Ξ θ (pj L1 U1 ψ j) (pj L0 U0 φ j) (Λ ^ 3 * K) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans T.l1
  have h0 := (hψ j).1
  refine nearForms_sub T (nearForms_pow_mul_bound T (hψ j) 3) ?_
  rw [show Λ ^ 3 * K = Λ * (Λ * (Λ * K)) by ring]
  refine nearForms_inv_s_mul T (nearForms_sum T _ _ _ (by positivity) fun k _ => ?_)
  rw [mul_comm _ (ik (U1 k j)), mul_comm _ (ik (U0 k j))]
  refine nearForms_mul T hK hε (hρ k j).2 (nearForms_sum T _ _ _ (by positivity) fun i _ => ?_)
  rw [mul_comm (ψ i), mul_comm (φ i)]
  exact nearForms_mul T hK hε (hρ k i).1 (hψ i)

theorem nearForms_nabla (hw : L0.w 0 = 1) (hw' : L1.w = L0.w) (hT : ∀ i j, HasNearComponents β β1 r K0 ε (L0.T i j) (L1.T i j)) (j : Fin R) :
    isBoundedWithImageNear β β1 r Ξ θ (L1.na ψ j) (L0.na φ j) (Λ ^ 2 * K) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans T.l1
  have h0 := (hψ j).1
  rw [show Λ ^ 2 * K = Λ * (Λ * K) by ring]
  have h1 : isBoundedWithImageNear β β1 r Ξ θ (EulerDerivationFractionField L1.w (ψ j)) (EulerDerivationFractionField L0.w (φ j)) (Λ * K) := by
    rw [hw']
    exact nearForms_euler T hw (hψ j)
  refine nearForms_inv_s_mul T (nearForms_sub T h1 (nearForms_sum T _ _ _ (by positivity) fun l _ => ?_))
  rw [mul_comm (ψ l), mul_comm (φ l)]
  exact nearForms_mul T hK hε (hT l j) (hψ l)

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
