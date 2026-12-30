import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.LeafAlgebra

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}
  {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}

theorem sum_sK_inv_mul_ik_rho_eq (H : StD L r hh U) (a : Fin f → LeafSeriesFractionField m CC) (l : Fin f) :
    ∑ j, (sK m CC)⁻¹ * (∑ k, a k * ik (U k j)) * ik (L.ρ l j) = a l := by
  have e : ∀ k, ∑ j, ik (U k j) * ik (L.ρ l j) = if l = k then sK m CC else 0 := fun k => by
    have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (H.hU k l)
    rw [map_sum, apply_ite ik, map_zero] at this
    simp only [map_mul] at this
    exact this
  have e1 : ∀ j, (sK m CC)⁻¹ * (∑ k, a k * ik (U k j)) * ik (L.ρ l j) =
      ∑ k, (sK m CC)⁻¹ * a k * (ik (U k j) * ik (L.ρ l j)) := fun j => by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
  simp only [← Finset.mul_sum, e, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linear_combination (a l) * inv_mul_cancel₀ (sK_ne (m := m) (CC := CC))

theorem pj_mem_W1 (H : StD L r hh U) (ψ : Fin R → LeafSeriesFractionField m CC) : pj L U ψ ∈ L.W1 := (mem_W1 L _).2 fun l => by
  have := sum_sK_inv_mul_ik_rho_eq H (fun k => ∑ i, ψ i * ik (L.ρ k i)) l
  simp only [pj, sub_mul, Finset.sum_sub_distrib]
  rw [this, sub_self]

theorem pj_eq_self_of_mem_W1 (ψ : Fin R → LeafSeriesFractionField m CC) (hψ : ψ ∈ L.W1) : pj L U ψ = ψ := by
  funext j
  simp only [pj, (mem_W1 L ψ).1 hψ, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]

theorem pj_eq_sum_smul_single (ψ : Fin R → LeafSeriesFractionField m CC) : pj L U ψ = ∑ j, ψ j • pj L U (Pi.single j 1) := by
  funext l
  have e1 : ∀ j k, ∑ i, (Pi.single j (1 : LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC) i * ik (L.ρ k i) = ik (L.ρ k j) :=
    fun j k => by simp [Pi.single_apply]
  simp only [pj, e1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp [Pi.single_apply]
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [IsUltrametricDist CC] [CharZero CC]

theorem MO_zero_of_mem_HH (H : StD L r hh U) (ψ : Fin R → LeafSeriesFractionField m CC) (hψ : ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) : MinorsMemPowerMulHolomorphic L r ψ 0 := by
  intro i j
  have hr : ∀ i, 0 ≤ r i := fun i => (H.rg.gen i).1.le
  let S := thickLeafHolomorphicSubring L.β r hr H.rg.add
  let z : Fin R → PS m CC := fun l => (if l = i then L.d j else 0) - (if l = j then L.d i else 0)
  have hz : ∀ l, z l ∈ HolomorphicFunctions L.β r := fun l => by
    have a1 : (if l = i then L.d j else 0) ∈ S := by split_ifs; exacts [H.hold j, S.zero_mem]
    have a2 : (if l = j then L.d i else 0) ∈ S := by split_ifs; exacts [H.hold i, S.zero_mem]
    exact S.sub_mem a1 a2
  have hz0 : ∑ l, z l * L.d l = 0 := by
    simp only [z, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  obtain ⟨g, hg, e⟩ := hψ.2 z hz hz0
  refine ⟨g, hg, ?_⟩
  rw [zpow_zero, one_mul, ← e]
  simp only [z, map_sub, apply_ite (ik : PS m CC →+* LeafSeriesFractionField m CC), map_zero, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mn, LeafModule₂.dK]

theorem mem_HH_of_MO_one (H : StD L r hh U) (ψ : Fin R → LeafSeriesFractionField m CC) (h1 : ψ ∈ L.W1) (hM : MinorsMemPowerMulHolomorphic L r ψ 1) :
    ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r) := by
  have hr : ∀ i, 0 ≤ r i := fun i => (H.rg.gen i).1.le
  let S := thickLeafHolomorphicSubring L.β r hr H.rg.add
  refine ⟨h1, fun z hz hz0 => ?_⟩
  choose y hy e using hM
  have hn : ∀ j, nr L hh ψ j = ik (∑ i, hh i * y j i) := fun j => by
    simp only [nr, e, zpow_one, map_sum, map_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (ik (hh i) * ik (y j i)) * inv_mul_cancel₀ (sK_ne (m := m) (CC := CC))
  have hz' : ∑ l, L.dK l * ik (z l) = 0 := by
    have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) hz0
    rw [map_sum, map_zero] at this
    simp only [map_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hψr : ∀ l, ψ l = nr L hh ψ l + ((sK m CC)⁻¹ * ∑ i, ik (hh i) * ψ i) * L.dK l := fun l => by
    have := congrFun (sub_normalization_eq_smul H ψ) l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  have hg : (∑ l, (∑ i, hh i * y l i) * z l) ∈ S :=
    S.sum_mem fun l _ => S.mul_mem (S.sum_mem fun i _ => S.mul_mem (H.coeffHolomorphic i) (hy l i)) (hz l)
  refine ⟨_, hg, ?_⟩
  calc ∑ l, ψ l * ik (z l) = ∑ l, nr L hh ψ l * ik (z l) +
        ((sK m CC)⁻¹ * ∑ i, ik (hh i) * ψ i) * ∑ l, L.dK l * ik (z l) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [hψr l]; ring
    _ = _ := by
        rw [hz', mul_zero, add_zero, map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hn, map_mul]

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
