import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafIsomorphisms.Inverse

namespace AbsoluteGrothendieck.DiscClassDeformation.LeafIsomorphisms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ}

theorem is_γs (y : L.Iso) : y.γK (sK m CC) = ik (MvPowerSeries.C (y.u 0)) * sK m CC := by
  rw [fractionCoord_eq_algebraMap_X, y.γK_eq, seriesTwist_X, map_mul]

theorem localizedNormLe_leafIso (hr : ∀ i, 0 ≤ r i) (y : L.Iso) {x : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe L.β r x K) :
    NLe L.β r (y.γK x) K := by
  obtain ⟨a, g, e, hg⟩ := hx
  refine ⟨a, MvPowerSeries.C ((y.u 0)⁻¹ ^ a) * tw (y.γ : CC →+* CC) y.u g, ?_, ?_⟩
  · rw [map_mul, ← y.γK_eq, ← e, map_mul, map_pow y.γK, is_γs, mul_pow, ← map_pow, ← map_pow]
    have : (ik (MvPowerSeries.C ((y.u 0)⁻¹ ^ a)) : LeafSeriesFractionField m CC) * ik (MvPowerSeries.C (y.u 0 ^ a)) = 1 := by
      rw [← map_mul, ← map_mul, ← mul_pow, inv_mul_cancel₀ (is_u_ne y 0), one_pow, map_one, map_one]
    linear_combination -(y.γK x * sK m CC ^ a) * this
  · simpa [y.u_norm] using HLe_C_mul hr ((y.u 0)⁻¹ ^ a) (HLe_tw y hg)

theorem localizedNormLe_finset_sum (hr : ∀ i, 0 ≤ r i) {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {ι : Type} (S : Finset ι)
    (x : ι → LeafSeriesFractionField m CC) {K : ℝ} (hx : ∀ i ∈ S, NLe β r (x i) K) : NLe β r (∑ i ∈ S, x i) K := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using NLe_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    simpa using NLe_add hr (hx a (Finset.mem_insert_self _ _)) (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem is_Bd (hr : ∀ i, 0 < r i) (ha : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (y : L.Iso) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ K, L.Bd r φ K → L.Bd r (ism L y φ) (K * C) := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  choose B hB using fun i j => (y.hol r hr i j).2
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, B i j ≤ C := by
    refine ⟨∑ x : Fin R × Fin R, |B x.1 x.2|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i j => ?_⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun x : Fin R × Fin R => |B x.1 x.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j)))
  refine ⟨C * C, mul_nonneg hC0 hC0, fun φ K hφ i j => ?_⟩
  have e : ism L y φ i * L.dK j - ism L y φ j * L.dK i =
      ∑ l, ∑ l', y.γK (φ l * L.dK l' - φ l' * L.dK l) * (ik (y.J' l i) * ik (y.J' l' j)) := by
    rw [← y.map_d j, ← y.map_d i]
    simp only [ism, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact localizedNormLe_finset_sum hr' _ _ fun l _ => localizedNormLe_finset_sum hr' _ _ fun l' _ => NLe_mul hr' ha (localizedNormLe_leafIso hr' y (hφ l l'))
    (NLe_mul hr' ha (NLe_of_HLe (HLe_mono (hB l i) (hC l i))) (NLe_of_HLe (HLe_mono (hB l' j) (hC l' j))))

theorem is_Gr (hr : ∀ i, 0 < r i) (ha : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (hw : L.w 0 = 1) {μ : ℝ}
    (hμ : 0 < μ) (h1 : 1 ≤ μ * r 0) (hW : ∀ ψ ∈ L.W0, L.LeafThetaConnection ψ ∈ L.W0) (hW1 : ∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1) (y : L.Iso)
    (hy : ∀ i : Fin m, ‖y.a i.succ‖ * r i.succ ≤ μ * r 0) (x : CC) (ψ : Fin R → LeafSeriesFractionField m CC) (hψ : ψ ∈ L.GrowthSpace r μ x) :
    ism L y ψ ∈ L.GrowthSpace r μ (y.map x) := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨h2, K, hK⟩ := hψ
  obtain ⟨C, hC0, hC⟩ := is_Bd hr ha y
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  refine ⟨(y.map_W1 ψ).2 h2, max K 0 * C, fun k => ?_⟩
  have := is_grow L hr ha hw hμ h1 hW (y.map x) (ik (MvPowerSeries.C (y.u 0)))
    ((sK m CC)⁻¹ * ik (∑ i : Fin m, MvPowerSeries.C (y.a i.succ) * MvPowerSeries.X i.succ))
    ⟨0, MvPowerSeries.C (y.u 0), by simp, by simpa [y.u_norm] using gaussLe_C (r := r) (y.u 0)⟩
    ⟨1, ∑ i : Fin m, MvPowerSeries.C (y.a i.succ) * MvPowerSeries.X i.succ, by field_simp, by
      rw [pow_one]
      exact gaussLe_sum hr' _ _ (by linarith) fun i _ =>
        gaussLe_mono (gaussLe_mul hr' (gaussLe_C _) (gaussLe_X hr' _)) (hy i)⟩
    (max K 0 * C) (mul_nonneg (le_max_right _ _) hC0)
    (fun l => ism L y (L.pol ((Polynomial.X - Polynomial.C x) ^ l) ψ)) (fun l => by
      have := hC _ _ (classNormLe_mono L (hr' 0) (hK l)
        (mul_le_mul_of_nonneg_right (le_max_left K 0) (pow_nonneg hμ.le l)))
      convert this using 1
      ring) (fun l => ?_) k
  · simpa only [pow_zero, connectionPolynomial_one] using this
  · set φ := L.pol ((Polynomial.X - Polynomial.C x) ^ l) ψ with hφ
    have h3 : φ ∈ L.W1 := connectionPolynomial_mem_of_stable L L.W1 (fun ψ h => nabla_mem_of_theta_stable L _ hW1 h) _ h2
    have h4 : L.LeafThetaConnection φ = sK m CC • (L.pol ((Polynomial.X - Polynomial.C x) ^ (l + 1)) ψ +
        (ik (MvPowerSeries.C x) : LeafSeriesFractionField m CC) • φ) := by
      rw [pow_succ', connectionPolynomial_mul, ← hφ, sub_eq_add_neg, ← map_neg, connectionPolynomial_add, connectionPolynomial_X, connectionPolynomial_C, map_neg, map_neg,
        neg_smul, neg_add_cancel_right, LeafModule₂.na, smul_inv_smul₀ hs]
    have h5 := L.W0.smul_mem (sK m CC)⁻¹ (y.map_Th φ h3)
    change (sK m CC)⁻¹ • (L.LeafThetaConnection (ism L y φ) - ism L y (L.LeafThetaConnection φ) - _ • ism L y φ) ∈ _ at h5
    rw [h4, leafIsoMap_smul, leafIsoMap_add, leafIsoMap_smul, is_γs, y.γK_eq, seriesTwist_C, Fin.sum_univ_succ] at h5
    convert h5 using 1
    simp only [LeafModule₂.na, LeafModule₂.Iso.map, map_add, map_mul, ← fractionCoord_eq_algebraMap_X, RingHom.coe_coe]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem leaf_isomorphism_properties (p : ℕ) [Fact p.Prime] : IsomorphismOfParts p := by
  intro hB _ CC _ _ _ _ _ m h R f L r μ ⟨hh, U, hD⟩ hC y hy x
  have bs := hB CC m h R f L r hh U hD
  have hr : ∀ i, 0 < r i := fun i => (hD.rg.gen i).1
  have key : ∀ y : L.Iso, (∀ i : Fin m, ‖y.a i.succ‖ * r i.succ ≤ μ * r 0) → ∀ x, ∀ ψ ∈ L.GrowthClassSpan r μ x,
      ism L y ψ ∈ L.GrowthClassSpan r μ (y.map x) := fun y hy x ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (is_Gr hr hD.rg.add hD.w0 hC.1 hC.2.1 bs.2.2.2.2.2.2.2.2.1
        bs.2.2.2.2.2.2.2.1 y hy x z hz)
    | zero =>
      have : ism L y 0 = 0 := by funext i; simp [ism]
      rw [this]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [leafIsoMap_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [leafIsoMap_smul]; exact Submodule.smul_mem _ _ ha
  have back : ∀ ψ ∈ L.GrowthClassSpan r μ (y.map x), is_inv y ψ ∈ L.GrowthClassSpan r μ x := fun ψ hψ => by
    have := key (is_symm y) (fun i => by
      show ‖-y.γ.symm (y.a i.succ / y.u i.succ)‖ * _ ≤ _
      rw [norm_neg, is_symm_norm, norm_div, y.u_norm, div_one]
      exact hy i) _ ψ hψ
    rwa [is_symm_map, leafIsoMap_symm_eq_inverse] at this
  refine ⟨fun ψ => ⟨fun h => inverse_leafIsoMap_apply y ψ ▸ back _ h, key y hy x ψ⟩, ?_⟩
  let j : L.GrowthClassSpan r μ x ≃+ L.GrowthClassSpan r μ (y.map x) :=
    { toFun := fun ψ => ⟨ism L y ψ, key y hy x _ ψ.2⟩
      invFun := fun ψ => ⟨is_inv y ψ, back _ ψ.2⟩
      left_inv := fun ψ => Subtype.ext (inverse_leafIsoMap_apply y _)
      right_inv := fun ψ => Subtype.ext (leafIsoMap_inverse_apply y _)
      map_add' := fun a b => Subtype.ext (leafIsoMap_add y _ _) }
  have := rank_eq_of_equiv_equiv (y.γK : LeafSeriesFractionField m CC → LeafSeriesFractionField m CC) j y.γK.bijective
    fun c ψ => Subtype.ext (leafIsoMap_smul y c _)
  unfold Module.finrank
  rw [this]

end
end AbsoluteGrothendieck.DiscClassDeformation.LeafIsomorphisms
