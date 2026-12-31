import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafIsomorphisms.Growth

namespace AbsoluteGrothendieck.DiscClassDeformation.LeafIsomorphisms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} {L : LeafModule₂ p CC m h R f}

theorem is_u_ne (y : L.Iso) (i : Fin (m + 1)) : y.u i ≠ 0 := fun h => by simpa [h] using y.u_norm i

theorem holomorphicNormLe_twist (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖)
    (u : Fin (m + 1) → CC) (hu : ∀ i, ‖u i‖ = 1) (q : (Fin h → ℤ_[p]) ≃ (Fin h → ℤ_[p]))
    (hq : ∀ i a, β i (q a) = u i * γ (β i a)) {r : Fin (m + 1) → ℝ} {g : PS m CC} {K : ℝ} (hg : HLe β r g K) :
    HLe β r (tw γ u g) K := by
  classical
  obtain ⟨T, v, rfl, hv⟩ := hg
  let e : (Fin (m + 1) → Fin h → ℤ_[p]) ≃ (Fin (m + 1) → Fin h → ℤ_[p]) := Equiv.piCongrRight fun _ => q
  refine ⟨T.map e.toEmbedding, fun b => tw γ u (v (e.symm b)), ?_, ?_⟩
  · rw [Finset.sum_map]
    show seriesTwistRingHom _ _ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, seriesTwistRingHom_apply, seriesTwistRingHom_apply, seriesTwist_expSeries]
    have ea : ∀ i, e a i = q (a i) := fun i => rfl
    have ex' : (fun i => u i * γ (β i (a i))) = fun i => β i (e.toEmbedding a i) :=
      funext fun i => by rw [Equiv.coe_toEmbedding, ea, hq]
    rw [ex']; simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact gaussLe_seriesTwist _ hγ _ hu (hv a ha)

theorem is_symm_norm (y : L.Iso) (x : CC) : ‖y.γ.symm x‖ = ‖x‖ := by rw [← y.γ_norm, RingEquiv.apply_symm_apply]

theorem is_tw_tw (y : L.Iso) (g : PS m CC) :
    tw (y.γ : CC →+* CC) y.u (tw (y.γ.symm : CC →+* CC) (fun i => y.γ.symm (y.u i)⁻¹) g) = g := by
  ext I
  rw [coeff_seriesTwist, coeff_seriesTwist, map_mul, map_prod]
  simp only [RingHom.coe_coe, map_pow, RingEquiv.apply_symm_apply]
  rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [← mul_pow, mul_inv_cancel₀ (is_u_ne y i), one_pow]

theorem leafIso_symm_apply_powerSeries (y : L.Iso) (g : PS m CC) :
    y.γK.symm (ik g) = ik (tw (y.γ.symm : CC →+* CC) (fun i => y.γ.symm (y.u i)⁻¹) g) := by
  rw [RingEquiv.symm_apply_eq, y.γK_eq, is_tw_tw]

def is_inv (y : L.Iso) (φ : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC :=
  fun r => ∑ l, y.γK.symm (φ l) * ik (tw (y.γ.symm : CC →+* CC) (fun i => y.γ.symm (y.u i)⁻¹) (y.J l r))

theorem is_vec (A B : Matrix (Fin R) (Fin R) (PS m CC)) (hAB : A * B = 1) (x : Fin R → LeafSeriesFractionField m CC) (r : Fin R) :
    ∑ l, (∑ j, x j * ik (A j l)) * ik (B l r) = x r := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ j, ∑ l, x j * ik (A j l) * ik (B l r) = x j * ik ((A * B) j r) := fun j => by
    rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_assoc]
  simp only [e, hAB, Matrix.one_apply]
  rw [Finset.sum_eq_single r (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem is_inv_eq (y : L.Iso) (φ : Fin R → LeafSeriesFractionField m CC) (r : Fin R) :
    is_inv y φ r = y.γK.symm (∑ l, φ l * ik (y.J l r)) := by
  simp only [is_inv, map_sum, map_mul, leafIso_symm_apply_powerSeries]

theorem leafIsoMap_inverse_apply (y : L.Iso) (φ : Fin R → LeafSeriesFractionField m CC) : ism L y (is_inv y φ) = φ := by
  funext r
  simp only [ism, is_inv_eq, RingEquiv.apply_symm_apply]
  exact is_vec _ _ y.inv φ r

theorem inverse_leafIsoMap_apply (y : L.Iso) (φ : Fin R → LeafSeriesFractionField m CC) : is_inv y (ism L y φ) = φ := by
  funext r
  rw [is_inv_eq, RingEquiv.symm_apply_eq]
  exact is_vec _ _ (mul_eq_one_comm.1 y.inv) (fun l => y.γK (φ l)) r

theorem leafIsoMap_add (y : L.Iso) (φ ψ : Fin R → LeafSeriesFractionField m CC) : ism L y (φ + ψ) = ism L y φ + ism L y ψ := by
  funext r
  simp only [ism, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem leafIsoMap_smul (y : L.Iso) (c : LeafSeriesFractionField m CC) (φ : Fin R → LeafSeriesFractionField m CC) : ism L y (c • φ) = y.γK c • ism L y φ := by
  funext r
  simp only [ism, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem is_inv_sub (y : L.Iso) (φ ψ : Fin R → LeafSeriesFractionField m CC) : is_inv y (φ - ψ) = is_inv y φ - is_inv y ψ := by
  funext r
  simp only [is_inv, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem is_inv_smul (y : L.Iso) (c : LeafSeriesFractionField m CC) (φ : Fin R → LeafSeriesFractionField m CC) :
    is_inv y (c • φ) = y.γK.symm c • is_inv y φ := by
  funext r
  simp only [is_inv, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem leafIsoMap_dK (y : L.Iso) : ism L y L.dK = L.dK := funext y.map_d

theorem is_inv_d (y : L.Iso) : is_inv y L.dK = L.dK := by
  conv_lhs => rw [← leafIsoMap_dK y]
  exact inverse_leafIsoMap_apply y _

def is_symm (y : L.Iso) : L.Iso where
  γ := y.γ.symm
  γ_norm := is_symm_norm y
  u := fun i => y.γ.symm (y.u i)⁻¹
  u_norm := fun i => by rw [is_symm_norm, norm_inv, y.u_norm, inv_one]
  q := y.q.symm
  hq := fun i a => by
    have := y.hq i (y.q.symm a)
    rw [Equiv.apply_symm_apply] at this
    rw [this, ← map_mul, inv_mul_cancel_left₀ (is_u_ne y i), RingEquiv.symm_apply_apply]
  γK := y.γK.symm
  γK_eq := leafIso_symm_apply_powerSeries y
  J := y.J'.map (seriesTwistRingHom (y.γ.symm : CC →+* CC) fun i => y.γ.symm (y.u i)⁻¹)
  J' := y.J.map (seriesTwistRingHom (y.γ.symm : CC →+* CC) fun i => y.γ.symm (y.u i)⁻¹)
  inv := by rw [← Matrix.map_mul, mul_eq_one_comm.1 y.inv, Matrix.map_one _ (map_zero _) (map_one _)]
  hol := fun r hr i j => by
    have key : ∀ g ∈ HolomorphicFunctions L.β r, tw (y.γ.symm : CC →+* CC) (fun i => y.γ.symm (y.u i)⁻¹) g ∈ HolomorphicFunctions L.β r :=
      fun g ⟨K, hK⟩ => ⟨K, holomorphicNormLe_twist L.β _ (is_symm_norm y) _
        (fun i => by rw [is_symm_norm, norm_inv, y.u_norm, inv_one]) y.q.symm (fun i a => by
          have := y.hq i (y.q.symm a)
          rw [Equiv.apply_symm_apply] at this
          rw [this, RingHom.coe_coe, ← map_mul, inv_mul_cancel_left₀ (is_u_ne y i), RingEquiv.symm_apply_apply]) hK⟩
    exact ⟨key _ (y.hol r hr i j).2, key _ (y.hol r hr i j).1⟩
  a := fun i => -y.γ.symm (y.a i / y.u i)
  map_d := fun r => congrFun (is_inv_d y) r
  map_W1 := fun ψ => by
    have := y.map_W1 (is_inv y ψ)
    rw [show (fun r => ∑ l, y.γK (is_inv y ψ l) * ik (y.J' l r)) = ψ from leafIsoMap_inverse_apply y ψ] at this
    exact this.symm
  map_Th := fun ψ hψ => by
    have h1 : is_inv y ψ ∈ L.W1 := (y.map_W1 _).1 (by
      rwa [show (fun r => ∑ l, y.γK (is_inv y ψ l) * ik (y.J' l r)) = ψ from leafIsoMap_inverse_apply y ψ])
    have h2 := y.map_Th _ h1
    rw [show (fun r => ∑ l, y.γK (is_inv y ψ l) * ik (y.J' l r)) = ψ from leafIsoMap_inverse_apply y ψ] at h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
    have h3 := congrArg (is_inv y) hc
    rw [is_inv_smul, is_inv_d, is_inv_sub, is_inv_sub, is_inv_smul,
      show is_inv y (fun r => ∑ l, y.γK (L.LeafThetaConnection (is_inv y ψ) l) * ik (y.J' l r)) = _ from inverse_leafIsoMap_apply y _,
      leafIso_symm_apply_powerSeries] at h3
    have h4 : tw (y.γ.symm : CC →+* CC) (fun i => y.γ.symm (y.u i)⁻¹)
        (∑ i, MvPowerSeries.C (y.a i) * MvPowerSeries.X i : PS m CC) =
        -∑ i, MvPowerSeries.C (-y.γ.symm (y.a i / y.u i)) * MvPowerSeries.X i := by
      rw [← seriesTwistRingHom_apply, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, seriesTwistRingHom_apply, seriesTwistRingHom_apply, seriesTwist_C, seriesTwist_X, div_eq_mul_inv, map_mul, map_neg, map_mul]
      simp only [RingHom.coe_coe]
      ring
    rw [h4, map_neg] at h3
    refine Submodule.mem_span_singleton.2 ⟨-y.γK.symm c, ?_⟩
    change _ = L.LeafThetaConnection (is_inv y ψ) - is_inv y (L.LeafThetaConnection ψ) - _ • is_inv y ψ
    rw [neg_smul, h3]
    funext i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem leafIsoMap_symm_eq_inverse (y : L.Iso) (φ : Fin R → LeafSeriesFractionField m CC) : ism L (is_symm y) φ = is_inv y φ := rfl

theorem is_symm_map (y : L.Iso) (x : CC) : (is_symm y).map (y.map x) = x := by
  show y.γ.symm (y.u 0)⁻¹ * y.γ.symm (y.u 0 * y.γ x + y.a 0) + -y.γ.symm (y.a 0 / y.u 0) = x
  rw [← map_mul, ← map_neg, ← map_add, RingEquiv.symm_apply_eq]
  have := is_u_ne y 0
  field_simp
  ring

end
end AbsoluteGrothendieck.DiscClassDeformation.LeafIsomorphisms
