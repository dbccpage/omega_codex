import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TwistNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC]

theorem HLe_tw_of (hr : ∀ i, 0 ≤ r i) (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC)
    (hu : ∀ i, ‖u i‖ = 1) (q : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) (hq : ∀ i a, β i (q a) = u i * γ (β i a))
    {g : PS m CC} {K : ℝ} (hg : HLe β r g K) : HLe β r (tw γ u g) K := by
  obtain ⟨T, v, rfl, hv⟩ := hg
  rw [← GaussPointLeaf.seriesTwistRingHom_apply, map_sum]
  refine HLe_sum_le hr _ _ fun a ha => ?_
  rw [map_mul, GaussPointLeaf.seriesTwistRingHom_apply, GaussPointLeaf.seriesTwistRingHom_apply, seriesTwist_expSeries]
  simpa only [hq] using HLe_ex (β := β) (fun i => q (a i)) (gaussLe_seriesTwist γ hγ u hu (hv a ha))

theorem NLe_map (hr : ∀ i, 0 ≤ r i) (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC)
    (hu : ∀ i, ‖u i‖ = 1) (q : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) (hq : ∀ i a, β i (q a) = u i * γ (β i a))
    (φ : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC) (hφ : ∀ g, φ (ik g) = ik (tw γ u g)) {x : LeafSeriesFractionField m CC} {K : ℝ}
    (hx : NLe β r x K) : NLe β r (φ x) K := by
  obtain ⟨a, g, e, hg⟩ := hx
  have hu0 : u 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  refine ⟨a, MvPowerSeries.C ((u 0)⁻¹ ^ a) * tw γ u g, ?_, ?_⟩
  · have e1 : φ (sK m CC) = ik (MvPowerSeries.C (u 0)) * sK m CC := by
      rw [fractionCoord_eq_algebraMap_X, hφ, GaussPointLeaf.seriesTwist_X, map_mul]
    have e2 : (ik (MvPowerSeries.C ((u 0)⁻¹ ^ a)) : LeafSeriesFractionField m CC) * ik (MvPowerSeries.C (u 0)) ^ a = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, map_one, map_one]
    rw [map_mul, ← hφ, ← e, map_mul, map_pow φ, e1, mul_pow]
    linear_combination (-(φ x * sK m CC ^ a)) * e2
  · simpa [hu] using HLe_C_mul hr ((u 0)⁻¹ ^ a) (HLe_tw_of hr γ hγ u hu q hq hg)

theorem NLe_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) {K : ℝ}
    (hF : ∀ x ∈ s, NLe β r (F x) K) : NLe β r (∑ x ∈ s, F x) K :=
  Finset.sum_induction F (fun f => NLe β r f K) (fun _ _ h1 h2 => by simpa using NLe_add hr h1 h2)
    NLe_zero hF

variable {R f : ℕ} {L : LeafModule₂ p CC m h R f}

theorem nle_gammaK (hr : ∀ i, 0 ≤ r i) (y : L.Iso) {x : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe L.β r x K) :
    NLe L.β r (y.γK x) K :=
  NLe_map hr (y.γ : CC →+* CC) y.γ_norm y.u y.u_norm y.q y.hq (y.γK : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC) y.γK_eq hx

theorem nle_gammaK_iff (hr : ∀ i, 0 ≤ r i) (y : L.Iso) {x : LeafSeriesFractionField m CC} {K : ℝ} :
    NLe L.β r (y.γK x) K ↔ NLe L.β r x K := by
  refine ⟨fun hx => ?_, nle_gammaK hr y⟩
  have hu0 : ∀ i, y.u i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [y.u_norm]; exact one_ne_zero)
  have hn : ∀ x, ‖y.γ.symm x‖ = ‖x‖ := fun x => by rw [← y.γ_norm, RingEquiv.apply_symm_apply]
  have := NLe_map hr (y.γ.symm : CC →+* CC) hn (fun i => y.γ.symm (y.u i)⁻¹)
    (fun i => by rw [hn, norm_inv, y.u_norm, inv_one]) y.q.symm (fun i a => y.γ.injective (by
      have := y.hq i (y.q.symm a)
      rw [Equiv.apply_symm_apply] at this
      simp [this, hu0 i])) (y.γK.symm : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC) (fun g => y.γK.injective (by
      rw [y.γK_eq, RingHom.coe_coe, RingEquiv.apply_symm_apply]
      congr 1
      ext I
      have hP : ∏ i, y.u i ^ I i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
      simp [GaussPointLeaf.coeff_seriesTwist, ← mul_assoc, hP])) hx
  simpa using this

theorem minor_vecMul_eq_sum_mul_minor {F : Type} [CommRing F] {R : ℕ} (ψ d : Fin R → F) (M : Fin R → Fin R → F) (i j : Fin R) :
    (∑ l, ψ l * M l i) * (∑ l, d l * M l j) - (∑ l, ψ l * M l j) * (∑ l, d l * M l i) =
      ∑ l, ∑ k, M l i * M k j * (ψ l * d k - ψ k * d l) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l k => ψ l * M l j * (d k * M k i)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem classNormLe_semilinear_bounded (hr : ∀ i, 0 < r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (y : L.Iso) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ (ψ : Fin R → LeafSeriesFractionField m CC) (K : ℝ),
      (L.Bd r ψ K → L.Bd r (fun j => ∑ l, y.γK (ψ l) * ik (y.J' l j)) (K0 * K)) ∧
      (L.Bd r (fun j => ∑ l, y.γK (ψ l) * ik (y.J' l j)) K → L.Bd r ψ (K0 * K)) := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  choose A hA using fun i j => (y.hol r hr i j).1
  choose A' hA' using fun i j => (y.hol r hr i j).2
  obtain ⟨c, hc⟩ := (Set.finite_range fun q : Fin R × Fin R => max (A q.1 q.2) (A' q.1 q.2)).bddAbove
  have hc' : ∀ i j, max (A i j) (A' i j) ≤ max c 1 := fun i j => (hc ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  have hJ : ∀ i j, NLe L.β r (ik (y.J i j)) (max c 1) := fun i j =>
    NLe_of_HLe (HLe_mono (hA i j) ((le_max_left _ _).trans (hc' i j)))
  have hJ' : ∀ i j, NLe L.β r (ik (y.J' i j)) (max c 1) := fun i j =>
    NLe_of_HLe (HLe_mono (hA' i j) ((le_max_right _ _).trans (hc' i j)))
  have inv : ∀ (φ : Fin R → LeafSeriesFractionField m CC) k, ∑ j, (∑ l, φ l * ik (y.J' l j)) * ik (y.J j k) = φ k := fun φ k => by
    have h1 : y.J' * y.J = 1 := mul_eq_one_comm.mp y.inv
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← map_mul, ← map_sum, ← Matrix.mul_apply, h1, Matrix.one_apply]
    simp [apply_ite]
  refine ⟨max c 1 * max c 1, by positivity, fun ψ K => ⟨fun hψ i j => ?_, fun hψ i j => ?_⟩⟩
  · rw [← y.map_d i, ← y.map_d j, minor_vecMul_eq_sum_mul_minor (fun l => y.γK (ψ l)) (fun l => y.γK (L.dK l)) fun l j => ik (y.J' l j)]
    refine NLe_sum hr' _ _ fun l _ => NLe_sum hr' _ _ fun k _ => ?_
    rw [← map_mul y.γK, ← map_mul y.γK, ← map_sub]
    exact NLe_mul hr' hβ (NLe_mul hr' hβ (hJ' l i) (hJ' k j)) (nle_gammaK hr' y (hψ l k))
  · have hd := inv fun l => y.γK (L.dK l)
    simp only [y.map_d] at hd
    rw [← nle_gammaK_iff hr' y, map_sub, map_mul, map_mul, ← inv (fun l => y.γK (ψ l)) i,
      ← inv (fun l => y.γK (ψ l)) j, ← hd i, ← hd j,
      minor_vecMul_eq_sum_mul_minor (fun j => ∑ l, y.γK (ψ l) * ik (y.J' l j)) L.dK fun l j => ik (y.J l j)]
    exact NLe_sum hr' _ _ fun l _ => NLe_sum hr' _ _ fun k _ =>
      NLe_mul hr' hβ (NLe_mul hr' hβ (hJ l i) (hJ k j)) (hψ l k)
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
