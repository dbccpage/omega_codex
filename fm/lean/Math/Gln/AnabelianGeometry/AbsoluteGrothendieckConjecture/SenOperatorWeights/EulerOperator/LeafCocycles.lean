import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.RowConnection

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

def leafRelationMap : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin f → LeafSeriesFractionField m CC) where
  toFun ψ k := ∑ r, ψ r * ik (L.ρ k r)
  map_add' ψ φ := by
    funext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem leafCocycles_eq_ker_leafRelationMap : L.W1 = LinearMap.ker (leafRelationMap L) := by
  rw [← Submodule.span_eq (LinearMap.ker (leafRelationMap L)), LeafModule₂.W1]
  congr 1
  ext ψ
  exact funext_iff.symm

theorem mem_W1 (ψ : Fin R → LeafSeriesFractionField m CC) : ψ ∈ L.W1 ↔ ∀ k, ∑ r, ψ r * ik (L.ρ k r) = 0 := by
  rw [leafCocycles_eq_ker_leafRelationMap]
  exact funext_iff

theorem mem_leafCoboundaries_iff (ψ : Fin R → LeafSeriesFractionField m CC) : ψ ∈ L.W0 ↔ ∃ c : LeafSeriesFractionField m CC, c • L.dK = ψ :=
  Submodule.mem_span_singleton

theorem dK_mem_W0 : L.dK ∈ L.W0 := Submodule.mem_span_singleton_self _

structure leafCompatibility : Prop where
  w0 : L.w 0 = 1
  d_th : ∀ r, ∑ l, L.T l r * L.d l = WeightedEulerOperator L.w (L.d r)
  d_ρ : ∀ k, ∑ r, L.ρ k r * L.d r = 0
  ρ_th : ∀ k, ∃ y : Fin (m + 1) → CC, ∀ r, WeightedEulerOperator L.w (L.ρ k r) + ∑ l, L.T r l * L.ρ k l =
    (1 + ∑ i, C (y i) * X i) * L.ρ k r
  d_ne : ∃ r, L.d r ≠ 0
  uni : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → PS m CC, ∀ l, ∑ i, u i * L.ρ l i = if l = k then L.d r else 0

variable {L} (hL : leafCompatibility L)
include hL

theorem theta_dK_eq_zero : L.LeafThetaConnection L.dK = 0 := by
  funext r
  have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (hL.d_th r)
  simp only [map_sum, map_mul] at this
  simp only [LeafModule₂.LeafThetaConnection, LeafModule₂.dK, fractionEuler_toFraction, ← this, mul_comm, sub_self, Pi.zero_apply]

theorem dK_ne_zero : L.dK ≠ 0 := fun h0 => by
  obtain ⟨r, hr⟩ := hL.d_ne
  exact toFraction_ne_zero hr (congrFun h0 r)

theorem dK_mem_W1 : L.dK ∈ L.W1 := (mem_W1 L _).2 fun k => by
  have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (hL.d_ρ k)
  simp only [map_sum, map_mul, map_zero] at this
  simpa only [LeafModule₂.dK, mul_comm] using this

theorem W0_le_W1 : L.W0 ≤ L.W1 := (Submodule.span_singleton_le_iff_mem _ _).2 (dK_mem_W1 hL)

theorem finrank_W0 : Module.finrank (LeafSeriesFractionField m CC) L.W0 = 1 := finrank_span_singleton (dK_ne_zero hL)

theorem Th_W0 : ∀ ψ ∈ L.W0, L.LeafThetaConnection ψ ∈ L.W0 := fun ψ hψ => by
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L ψ).1 hψ
  rw [rowTheta_smul, theta_dK_eq_zero hL, smul_zero, add_zero]
  exact Submodule.smul_mem _ _ (dK_mem_W0 L)

theorem theta_mem_leafCocycles : ∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1 := fun ψ hψ => (mem_W1 L _).2 fun k => by
  have h0 := (mem_W1 L ψ).1 hψ k
  obtain ⟨y, hy⟩ := hL.ρ_th k
  generalize (1 + ∑ i, C (y i) * X i : PS m CC) = a at hy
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

theorem nabla_mem_W0 : ∀ ψ ∈ L.W0, L.na ψ ∈ L.W0 := fun _ hψ => nabla_mem_of_theta_stable L _ (Th_W0 hL) hψ
theorem nabla_mem_W1 : ∀ ψ ∈ L.W1, L.na ψ ∈ L.W1 := fun _ hψ => nabla_mem_of_theta_stable L _ (theta_mem_leafCocycles hL) hψ
theorem pol_W0 (P : Polynomial CC) : ∀ ψ ∈ L.W0, L.pol P ψ ∈ L.W0 :=
  fun _ hψ => connectionPolynomial_mem_of_stable L _ (nabla_mem_W0 hL) P hψ
theorem pol_W1 (P : Polynomial CC) : ∀ ψ ∈ L.W1, L.pol P ψ ∈ L.W1 :=
  fun _ hψ => connectionPolynomial_mem_of_stable L _ (nabla_mem_W1 hL) P hψ

theorem range_leafRelationMap_eq_top : LinearMap.range (leafRelationMap L) = ⊤ := by
  obtain ⟨r, hr⟩ := hL.d_ne
  choose u hu using hL.uni r
  refine eq_top_iff.2 fun x _ => ?_
  refine ⟨∑ k, (x k / ik (L.d r)) • fun i => ik (u k i), ?_⟩
  funext l
  have e : ∀ k, leafRelationMap L (fun i => ik (u k i)) l = if l = k then ik (L.d r) else 0 := fun k => by
    have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (hu k l)
    rw [map_sum, apply_ite ik, map_zero] at this
    simp only [map_mul] at this
    exact this
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact div_mul_cancel₀ _ (toFraction_ne_zero hr)

theorem finrank_W1 : Module.finrank (LeafSeriesFractionField m CC) L.W1 + f = R := by
  have := LinearMap.finrank_range_add_finrank_ker (leafRelationMap L)
  rw [range_leafRelationMap_eq_top hL, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, ← leafCocycles_eq_ker_leafRelationMap] at this
  omega

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
