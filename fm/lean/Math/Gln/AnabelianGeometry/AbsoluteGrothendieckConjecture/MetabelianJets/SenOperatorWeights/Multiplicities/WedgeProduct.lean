import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.LocalisedComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafCocycles

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Matrix

noncomputable section

def sh_w {K : Type} [Field K] {R : ℕ} (d : Fin R → K) (i j : Fin R) : (Fin R → K) →ₗ[K] K where
  toFun ψ := ψ i * d j - ψ j * d i
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem sh_w_apply {K : Type} [Field K] {R : ℕ} (d ψ : Fin R → K) (i j : Fin R) :
    sh_w d i j ψ = ψ i * d j - ψ j * d i := rfl

theorem sh_w_mat {K : Type} [Field K] {R R' : ℕ} (A : Matrix (Fin R') (Fin R) K) (d ψ : Fin R → K)
    (i j : Fin R') : sh_w (A *ᵥ d) i j (A *ᵥ ψ) = ∑ l, ∑ k, A i l * A j k * sh_w d l k ψ := by
  simp only [sh_w_apply, mulVec, dotProduct, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h h' R f : ℕ}

omit [IsUltrametricDist CC] [CharZero CC] in
theorem wedge_differential_eq_zero_of_mem (L : LeafModule₂ p CC 0 h' R f) {ψ : Fin R → LeafSeriesFractionField 0 CC} (hψ : ψ ∈ L.W0) (i j : Fin R) :
    sh_w L.dK i j ψ = 0 := by
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L _).1 hψ
  rw [map_smul, sh_w_apply, mul_comm, sub_self, smul_zero]

omit [IsUltrametricDist CC] [CharZero CC] in
theorem sh_w_sum (L : LeafModule₂ p CC 0 h' R f) {ι : Type} (Q : Finset ι) (e : ι → LeafSeriesFractionField 0 CC) {φ : Fin R → LeafSeriesFractionField 0 CC}
    (u : ι → Fin R → LeafSeriesFractionField 0 CC) (hφ : φ - ∑ q ∈ Q, e q • u q ∈ L.W0) (i j : Fin R) :
    sh_w L.dK i j φ = ∑ q ∈ Q, e q * sh_w L.dK i j (u q) := by
  have := wedge_differential_eq_zero_of_mem L hφ i j
  rw [map_sub, map_sum, sub_eq_zero] at this
  rw [this]
  exact Finset.sum_congr rfl fun q _ => map_smul _ _ _

theorem sh_dec (L : LeafModule₂ p CC 0 h' R f) (hL : leafCompatibility L) {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ}
    {Q : Finset (Fin h → ℤ_[p])} (hC : localisationDirectSumComponents β L.β r Q) (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (hd : ∀ i, L.dK i ∈ sh_O L.β r hr hβ)
    (hρ : ∀ k i, (ik (L.ρ k i) : LeafSeriesFractionField 0 CC) ∈ sh_O L.β r hr hβ) {φ : Fin R → LeafSeriesFractionField 0 CC} (h1 : φ ∈ L.W1)
    (hw : ∀ i j, ∃ K, NLe β r (sh_w L.dK i j φ) K) :
    ∃ u : (Fin h → ℤ_[p]) → Fin R → LeafSeriesFractionField 0 CC,
      (∀ q ∈ Q, u q ∈ L.W1 ∧ ∀ i j, sh_w L.dK i j (u q) ∈ sh_O L.β r hr hβ) ∧
      φ - ∑ q ∈ Q, sh_e β q • u q ∈ L.W0 := by
  obtain ⟨j0, hj⟩ := Function.ne_iff.1 (dK_ne_zero hL)
  have hj0 : L.dK j0 ≠ 0 := hj
  choose K hK using hw
  choose t ht et using fun i j => hC.dec _ _ (hK i j)
  have htO : ∀ i j, ∀ q ∈ Q, t i j q ∈ sh_O L.β r hr hβ := fun i j q hq => ⟨_, ht i j q hq⟩
  refine ⟨fun q i => t i j0 q / L.dK j0, fun q hq => ⟨(mem_W1 L _).2 fun k => ?_, fun i j => ?_⟩, ?_⟩
  · have := hC.uni (fun q => ∑ i, t i j0 q * ik (L.ρ k i)) 0
      (fun q hq => Subring.sum_mem (sh_O L.β r hr hβ) fun i _ => Subring.mul_mem _ (htO i j0 q hq) (hρ k i))
      (fun q _ => (sh_O L.β r hr hβ).zero_mem) (by
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, ← et, sh_w_apply, sub_mul, Finset.sum_sub_distrib]
        have a1 := (mem_W1 L _).1 h1 k
        have a2 := (mem_W1 L _).1 (dK_mem_W1 hL) k
        have b1 : ∑ i, φ i * L.dK j0 * ik (L.ρ k i) = L.dK j0 * ∑ i, φ i * ik (L.ρ k i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have b2 : ∑ i, φ j0 * L.dK i * ik (L.ρ k i) = φ j0 * ∑ i, L.dK i * ik (L.ρ k i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [b1, b2, a1, a2]; simp) q hq
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this]; simp
  · have := hC.uni (fun q => t i j0 q * L.dK j - t j j0 q * L.dK i) (fun q => t i j q * L.dK j0)
      (fun q hq => Subring.sub_mem (sh_O L.β r hr hβ) (Subring.mul_mem _ (htO i j0 q hq) (hd j))
        (Subring.mul_mem _ (htO j j0 q hq) (hd i)))
      (fun q hq => Subring.mul_mem (sh_O L.β r hr hβ) (htO i j q hq) (hd j0)) (by
        simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, ← et, sh_w_apply]
        ring) q hq
    have e : sh_w L.dK i j (fun i => t i j0 q / L.dK j0) = t i j q := by
      rw [sh_w_apply]
      field_simp
      linear_combination this
    rw [e]; exact htO i j q hq
  · refine (mem_leafCoboundaries_iff L _).2 ⟨φ j0 / L.dK j0, funext fun i => ?_⟩
    have e := et i j0
    rw [sh_w_apply] at e
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, ← mul_div_assoc, ← Finset.sum_div, ← e]
    field_simp
    ring

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
