import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.HolomorphicRing

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem HLe_mul_of [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i)
    (hex : ∀ y z : Fin (m + 1) → CC, ex y * ex z = (ex (y + z) : PS m CC))
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {f g : PS m CC} {K L : ℝ}
    (hf : HLe β r f K) (hg : HLe β r g L) : HLe β r (f * g) (K * L) := by
  classical
  obtain ⟨T, u, rfl, hu⟩ := hf
  obtain ⟨T', v, rfl, hv⟩ := hg
  refine ⟨(T ×ˢ T').image (fun q => q.1 + q.2),
    fun c => ∑ q ∈ (T ×ˢ T').filter (fun q => q.1 + q.2 = c), u q.1 * v q.2, ?_, ?_⟩
  · have key : ∀ q : (Fin (m + 1) → Fin h → ℤ_[p]) × (Fin (m + 1) → Fin h → ℤ_[p]),
        ex (fun i => β i (q.1 i)) * u q.1 * (ex (fun i => β i (q.2 i)) * v q.2) =
        ex (fun i => β i ((q.1 + q.2) i)) * (u q.1 * v q.2) := fun q => by
      have e : (fun i => β i ((q.1 + q.2) i)) = (fun i => β i (q.1 i)) + fun i => β i (q.2 i) :=
        funext fun i => by simp [Pi.add_apply, hβ]
      rw [e, ← hex]; ring
    calc (∑ a ∈ T, ex (fun i => β i (a i)) * u a) * (∑ b ∈ T', ex (fun i => β i (b i)) * v b)
        = ∑ q ∈ T ×ˢ T', ex (fun i => β i ((q.1 + q.2) i)) * (u q.1 * v q.2) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key (a, b)
      _ = _ := by
          refine (Finset.sum_fiberwise_of_maps_to
            (fun q hq => Finset.mem_image_of_mem (fun q => q.1 + q.2) hq) _).symm.trans ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [(Finset.mem_filter.mp hq).2]
  · intro c hc
    obtain ⟨q0, hq0, -⟩ := Finset.mem_image.mp hc
    have hS : ∀ q ∈ T ×ˢ T', HasGaussNormLe r (u q.1 * v q.2) (K * L) := fun q hq =>
      gaussLe_mul hr (hu _ (Finset.mem_product.mp hq).1) (hv _ (Finset.mem_product.mp hq).2)
    exact gaussLe_sum hr _ _ (Le_nonneg hr (hS q0 hq0)) fun q hq => hS q (Finset.mem_filter.mp hq).1

theorem HLe_C (hβ0 : ∀ i, β i 0 = 0) (c : CC) : HLe β r (MvPowerSeries.C c : PS m CC) ‖c‖ :=
  HLe_of_Le hβ0 (gaussLe_C c)

theorem HLe_X (hβ0 : ∀ i, β i 0 = 0) (hr : ∀ i, 0 ≤ r i) (j : Fin (m + 1)) :
    HLe β r (MvPowerSeries.X j : PS m CC) (r j) := HLe_of_Le hβ0 (gaussLe_X hr j)

def holomorphicSubringOfExpAdd [IsUltrametricDist CC] (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hex : ∀ y z : Fin (m + 1) → CC, ex y * ex z = (ex (y + z) : PS m CC))
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) : Subring (PS m CC) where
  carrier := HolomorphicFunctions β r
  zero_mem' := ⟨0, HLe_zero⟩
  one_mem' := ⟨‖(1 : CC)‖, by simpa using HLe_C (r := r) (m := m) (additiveForm_apply_zero hβ) 1⟩
  add_mem' := fun ⟨K, hK⟩ ⟨L, hL⟩ => ⟨_, HLe_add hr hK hL⟩
  mul_mem' := fun ⟨K, hK⟩ ⟨L, hL⟩ => ⟨_, HLe_mul_of hr hex hβ hK hL⟩
  neg_mem' := fun ⟨K, hK⟩ => ⟨K, HLe_neg hK⟩

theorem mem_holomorphic_ring_iff_mem_Hl [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i)
    (hex : ∀ y z : Fin (m + 1) → CC, ex y * ex z = (ex (y + z) : PS m CC))
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (f : PS m CC) :
    f ∈ holomorphicSubringOfExpAdd β r hr hex hβ ↔ f ∈ HolomorphicFunctions β r := Iff.rfl
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
