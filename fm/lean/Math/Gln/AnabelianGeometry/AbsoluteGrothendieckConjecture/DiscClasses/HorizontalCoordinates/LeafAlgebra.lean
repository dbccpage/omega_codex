import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}
  {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}

theorem sum_ik_mul_dK_eq_sK (H : StD L r hh U) : ∑ i, ik (hh i) * L.dK i = sK m CC := by
  have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) H.hd
  rw [map_sum] at this
  simp only [map_mul] at this
  exact this

theorem dK_ne_zero₂ (H : StD L r hh U) : L.dK ≠ 0 := fun h0 => by
  have := sum_ik_mul_dK_eq_sK H
  rw [h0] at this
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact sK_ne this.symm

theorem mem_coboundaries_iff_minors_eq_zero (H : StD L r hh U) (ψ : Fin R → LeafSeriesFractionField m CC) : ψ ∈ L.W0 ↔ ∀ i j, mn L ψ i j = 0 := by
  constructor
  · intro hψ i j
    obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L ψ).1 hψ
    simp only [mn, Pi.smul_apply, smul_eq_mul]; ring
  · intro h0
    refine (mem_leafCoboundaries_iff L ψ).2 ⟨(sK m CC)⁻¹ * ∑ i, ik (hh i) * ψ i, ?_⟩
    funext j
    have e : (∑ i, ik (hh i) * ψ i) * L.dK j = ψ j * sK m CC := by
      rw [← sum_ik_mul_dK_eq_sK H, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h0 i j
      simp only [mn] at this
      linear_combination ik (hh i) * this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, e]
    linear_combination (ψ j) * inv_mul_cancel₀ (sK_ne (m := m) (CC := CC))

theorem sub_normalization_eq_smul (H : StD L r hh U) (ψ : Fin R → LeafSeriesFractionField m CC) :
    ψ - nr L hh ψ = ((sK m CC)⁻¹ * ∑ i, ik (hh i) * ψ i) • L.dK := by
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nr, mn]
  have e : ∑ i, ik (hh i) * (ψ j * L.dK i - ψ i * L.dK j) =
      ψ j * sK m CC - (∑ i, ik (hh i) * ψ i) * L.dK j := by
    rw [← sum_ik_mul_dK_eq_sK H, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linear_combination (-(ψ j)) * inv_mul_cancel₀ (sK_ne (m := m) (CC := CC))

theorem nr_W0 (H : StD L r hh U) (ψ : Fin R → LeafSeriesFractionField m CC) : ψ - nr L hh ψ ∈ L.W0 := by
  rw [sub_normalization_eq_smul H]; exact Submodule.smul_mem _ _ (dK_mem_W0 L)

theorem dK_mem_W1₂ (H : StD L r hh U) : L.dK ∈ L.W1 := (mem_W1 L _).2 fun k => by
  have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (H.dρ k)
  simp only [map_sum, map_mul, map_zero] at this
  exact this

theorem leaf_coboundaries_le_cocycles (H : StD L r hh U) : L.W0 ≤ L.W1 :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (dK_mem_W1₂ H)

theorem Th_dK_eq_zero (H : StD L r hh U) : L.LeafThetaConnection L.dK = 0 := by
  funext i
  have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (H.auxiliaryDerivationDatum i)
  simp only [map_sum, map_mul] at this
  simp only [LeafModule₂.LeafThetaConnection, LeafModule₂.dK, fractionEuler_toFraction, this, sub_self, Pi.zero_apply]

theorem growthVectors_mem_coboundaries (H : StD L r hh U) : ∀ ψ ∈ L.W0, L.LeafThetaConnection ψ ∈ L.W0 := fun ψ hψ => by
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L ψ).1 hψ
  rw [rowTheta_smul, Th_dK_eq_zero H, smul_zero, add_zero]
  exact Submodule.smul_mem _ _ (dK_mem_W0 L)

theorem growthVectors_mem_cocycles (H : StD L r hh U) : ∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1 := fun ψ hψ => (mem_W1 L _).2 fun k => by
  have h0 := (mem_W1 L ψ).1 hψ k
  obtain ⟨a, hy⟩ := H.ρth k
  have h1 := congrArg (EulerDerivationFractionField L.w) h0
  simp only [fractionEuler_sum, fractionEuler_mul, fractionEuler_toFraction, fractionEuler_zero, Finset.sum_add_distrib] at h1
  have h2 : ∑ r, ψ r * ik (WeightedEulerOperator L.w (L.ρ k r)) + ∑ r, ∑ l, ψ r * ik (L.T r l) * ik (L.ρ k l) =
      ik a * ∑ r, ψ r * ik (L.ρ k r) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (hy r)
    simp only [map_add, map_sum, map_mul] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    linear_combination ψ r * this
  rw [h0, mul_zero, Finset.sum_comm] at h2
  simp only [LeafModule₂.LeafThetaConnection, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  linear_combination h1 - h2

theorem range_leafRelation_eq_top (H : StD L r hh U) : LinearMap.range (leafRelationMap L) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  refine ⟨∑ k, (x k * (sK m CC)⁻¹) • fun i => ik (U k i), ?_⟩
  funext l
  have e : ∀ k, leafRelationMap L (fun i => ik (U k i)) l = if l = k then sK m CC else 0 := fun k => by
    have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (H.hU k l)
    rw [map_sum, apply_ite ik, map_zero] at this
    simp only [map_mul] at this
    exact this
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact inv_mul_cancel_right₀ sK_ne _

theorem finrank_leaf_cocycles_add (H : StD L r hh U) : Module.finrank (LeafSeriesFractionField m CC) L.W1 + f = R := by
  have := LinearMap.finrank_range_add_finrank_ker (leafRelationMap L)
  rw [range_leafRelation_eq_top H, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, ← leafCocycles_eq_ker_leafRelationMap] at this
  omega

theorem mn_Th_eq (H : StD L r hh U) (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) :
    mn L (L.LeafThetaConnection ψ) i j = EulerDerivationFractionField L.w (mn L ψ i j) -
      ∑ l, (ik (L.T l i) * mn L ψ l j + ik (L.T l j) * mn L ψ i l) := by
  have ed : ∀ j, EulerDerivationFractionField L.w (L.dK j) = ∑ l, L.dK l * ik (L.T l j) := fun j => by
    have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (H.auxiliaryDerivationDatum j)
    simp only [map_sum, map_mul] at this
    simp only [LeafModule₂.dK, fractionEuler_toFraction, this]
  simp only [mn, LeafModule₂.LeafThetaConnection, fractionEuler_sub, fractionEuler_mul, ed, sub_mul, Finset.sum_mul, Finset.mul_sum, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf
  have s1 : ∀ a b : Fin R, ∑ x, L.dK a * ik (L.T x b) * ψ x = ∑ x, L.dK a * ψ x * ik (L.T x b) :=
    fun a b => Finset.sum_congr rfl fun _ _ => by ring
  have s2 : ∀ a b : Fin R, ∑ x, ψ a * ik (L.T x b) * L.dK x = ∑ x, ψ a * L.dK x * ik (L.T x b) :=
    fun a b => Finset.sum_congr rfl fun _ _ => by ring
  simp only [s1, s2]; ring

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
