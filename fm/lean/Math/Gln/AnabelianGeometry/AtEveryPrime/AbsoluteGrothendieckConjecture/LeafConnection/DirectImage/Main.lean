import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.LevelZeroComparison

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

def levelFunctionFractionsAtEveryPrime : Subfield (LeafSeriesFractionField m Z.G.CC) := Subfield.closure ((levelJFunctionsAtEveryPrime Z).map (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) : Set _)

theorem ik_mem_levelFunctionFractions_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ levelJFunctionsAtEveryPrime Z) : ik f ∈ levelFunctionFractionsAtEveryPrime Z := Subfield.subset_closure ⟨f, hf, rfl⟩

theorem m1_K_frac_atEveryPrime {x : LeafSeriesFractionField m Z.G.CC} (hx : x ∈ levelFunctionFractionsAtEveryPrime Z) : ∃ f ∈ levelJFunctionsAtEveryPrime Z, ∃ g ∈ levelJFunctionsAtEveryPrime Z, g ≠ 0 ∧ x = ik f / ik g := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.mp hx
  rw [Subring.closure_eq] at hy hz
  obtain ⟨f, hf, rfl⟩ := hy
  obtain ⟨g, hg, rfl⟩ := hz
  rcases eq_or_ne g 0 with rfl | h
  · exact ⟨0, (levelJFunctionsAtEveryPrime Z).zero_mem, 1, (levelJFunctionsAtEveryPrime Z).one_mem, one_ne_zero, by simp⟩
  · exact ⟨f, hf, g, hg, h, rfl⟩

theorem euler_mem_levelFunctionFractions_atEveryPrime {x : LeafSeriesFractionField m Z.G.CC} (hx : x ∈ levelFunctionFractionsAtEveryPrime Z) : EulerDerivationFractionField Z.B.wt x ∈ levelFunctionFractionsAtEveryPrime Z := by
  obtain ⟨f, hf, g, hg, -, rfl⟩ := m1_K_frac_atEveryPrime Z hx
  have hE : ∀ u ∈ levelJFunctionsAtEveryPrime Z, ik (WeightedEulerOperator Z.B.wt u) ∈ levelFunctionFractionsAtEveryPrime Z := fun u hu => ik_mem_levelFunctionFractions_atEveryPrime Z
    (euler_mem_genericCharacterSums (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) _ hu)
  rw [fractionEuler_div, fractionEuler_toFraction, fractionEuler_toFraction]
  exact div_mem (sub_mem (mul_mem (hE f hf) (ik_mem_levelFunctionFractions_atEveryPrime Z hg)) (mul_mem (ik_mem_levelFunctionFractions_atEveryPrime Z hf) (hE g hg)))
    (pow_mem (ik_mem_levelFunctionFractions_atEveryPrime Z hg) 2)

theorem m1_K_T_atEveryPrime (σ : Z.Y.Γ) {x : LeafSeriesFractionField m Z.G.CC} (hx : x ∈ levelFunctionFractionsAtEveryPrime Z) : Z.τK σ x ∈ levelFunctionFractionsAtEveryPrime Z := by
  obtain ⟨f, hf, g, hg, -, rfl⟩ := m1_K_frac_atEveryPrime Z hx
  rw [map_div₀, Z.fieldAction_embedding, Z.fieldAction_embedding]
  exact div_mem (ik_mem_levelFunctionFractions_atEveryPrime Z (m1_T_D1_atEveryPrime Z σ hf)) (ik_mem_levelFunctionFractions_atEveryPrime Z (m1_T_D1_atEveryPrime Z σ hg))

theorem m1_K_uniq_atEveryPrime (x : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC) (hx : ∀ i, x i ∈ levelFunctionFractionsAtEveryPrime Z) (h0 : ∑ i, ik (basisBracketSeriesAtEveryPrime Z i) * x i = 0)
    (k : Fin Z.Nx) : x k = 0 := by
  classical
  choose f hf g hg hg0 e using fun i => m1_K_frac_atEveryPrime Z (hx i)
  have h1 : ∀ i, (ik (f i * ∏ j ∈ Finset.univ.erase i, g j) : LeafSeriesFractionField m Z.G.CC) = x i * ik (∏ j, g j) := fun i => by
    have := toFraction_ne_zero (hg0 i)
    rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i), e i, map_mul, map_mul]
    field_simp
  have := m1_D_uniq_atEveryPrime Z (fun i => f i * ∏ j ∈ Finset.univ.erase i, g j)
    (fun i => mul_mem (hf i) (prod_mem fun j _ => hg j)) (toFraction_injective₂ (by
      rw [map_sum, map_zero]
      rw [Finset.sum_congr rfl fun i _ => by rw [map_mul, h1, ← mul_assoc], ← Finset.sum_mul, h0, zero_mul])) k
  have h2 := h1 k
  rw [this, map_zero] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_right (toFraction_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hg0 j))

theorem eq_zero_of_sm_eq_zero_atEveryPrime {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ I, x I ∈ levelFunctionFractionsAtEveryPrime Z) (h0 : Z.sm 0 x = 0) : x = 0 := by
  funext I
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective I
  refine m1_K_uniq_atEveryPrime Z (fun i => x (finProdFinEquiv (l, i))) (fun _ => hx _) ?_ i
  simpa only [sm_apply_eq_sum_basisBracketSeries_atEveryPrime, m1_F_zero_atEveryPrime, Pi.zero_apply] using congrFun h0 l

theorem m1_K_vec_atEveryPrime (W : Z.M1) {M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)}
    (hM : entriesInSubring (levelJFunctionsAtEveryPrime Z) M) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ I, x I ∈ levelFunctionFractionsAtEveryPrime Z) (I : Fin (Z.M.R * Z.Nx)) :
    (W.mK 0 M).mulVec x I ∈ levelFunctionFractionsAtEveryPrime Z := by
  rw [Matrix.mulVec, dotProduct]
  refine sum_mem fun J _ => mul_mem ?_ (hx J)
  simp only [LeafModuleData.mK, Matrix.map_apply, specialisation_zero_eq_self]
  exact div_mem (ik_mem_levelFunctionFractions_atEveryPrime Z (hM _ _)) (pow_mem (ik_mem_levelFunctionFractions_atEveryPrime Z (m1_q_mem_atEveryPrime Z)) _)

theorem nabla_mem_levelFunctionFractions_atEveryPrime (W : Z.M1) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ I, x I ∈ levelFunctionFractionsAtEveryPrime Z) (I : Fin (Z.M.R * Z.Nx)) :
    W.na Z.B.wt 0 x I ∈ levelFunctionFractionsAtEveryPrime Z :=
  add_mem (mul_mem (inv_mem (ik_mem_levelFunctionFractions_atEveryPrime Z (X_mem_levelJFunctions_atEveryPrime Z 0))) (euler_mem_levelFunctionFractions_atEveryPrime Z (hx I))) (m1_K_vec_atEveryPrime Z W W.A_mem hx I)

theorem m1_K_single_atEveryPrime (J I : Fin (Z.M.R * Z.Nx)) : (Pi.single J 1 : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) I ∈ levelFunctionFractionsAtEveryPrime Z := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem sm_zero_sub_atEveryPrime (x y : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) : Z.sm 0 (x - y) = Z.sm 0 x - Z.sm 0 y := by
  simp only [sm_eq_blockCombinationMatrix_mulVec_atEveryPrime, Matrix.mulVec_sub]

theorem sm_zero_smul_atEveryPrime (c : LeafSeriesFractionField m Z.G.CC) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) : Z.sm 0 (c • x) = c • Z.sm 0 x := by
  simp only [sm_eq_blockCombinationMatrix_mulVec_atEveryPrime, Matrix.mulVec_smul]

theorem m1_T_E_atEveryPrime (σ : Z.Y.Γ) (c : LeafSeriesFractionField m Z.G.CC) : Z.τK σ ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt c) =
    ik (MvPowerSeries.C (Z.v σ)) * ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt (Z.τK σ c)) := by
  have h1 := fractionEuler_comm_of_extends_twist Z.B.wt _ _ (Z.τK σ : LeafSeriesFractionField m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) (Z.fieldAction_embedding σ) c
  simp only [RingHom.coe_coe] at h1
  have h2 : Z.v σ = (Z.Y.ch σ (Z.B.wt 0))⁻¹ := by simp [LeafData₂AtEveryPrime.v, Gal.ch, LatticeWithFormBasis.wt]
  have h3 := map_inv₀ ((ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC).comp MvPowerSeries.C) (Z.Y.ch σ (Z.B.wt 0))
  simp only [RingHom.comp_apply] at h3
  rw [map_mul, map_inv₀, h1, fractionCoord_eq_X_zero, Z.fieldAction_embedding, Gal.act, seriesTwist_X, map_mul, h2, h3, mul_inv, mul_assoc]

theorem m1_conn_atEveryPrime (W : Z.M0) (hW : W.Conn Z.B.wt Z.τK Z.v) : (directImageModuleAtEveryPrime Z W).Conn Z.B.wt Z.τK Z.v := by
  set V := directImageModuleAtEveryPrime Z W with hV
  refine ⟨fun x hx => ?_, fun σ x hx => ?_⟩
  · have := m1_semi (fun y => (V.mK 0 V.e).mulVec (V.na Z.B.wt 0 ((V.mK 0 V.e).mulVec y)) -
      V.na Z.B.wt 0 ((V.mK 0 V.e).mulVec y)) id (fun y z => ?_) (fun c y => ?_) (fun J => ?_) x
    · rw [hx] at this; exact sub_eq_zero.mp this
    · simp only [Matrix.mulVec_add, specialised_nabla_add_atEveryPrime]; abel
    · have h := m1_idem_atEveryPrime Z V 0 y
      rw [LeafModuleData.In] at h
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, specialised_nabla_smul_leibniz_atEveryPrime, h, id, smul_sub]; abel
    · have hk := nabla_mem_levelFunctionFractions_atEveryPrime Z V (m1_K_vec_atEveryPrime Z V V.e_mem (m1_K_single_atEveryPrime Z J))
      refine eq_zero_of_sm_eq_zero_atEveryPrime Z (fun I => sub_mem (m1_K_vec_atEveryPrime Z V V.e_mem hk I) (hk I)) ?_
      rw [sm_zero_sub_atEveryPrime, hV, m1_link_e_atEveryPrime, sm_directImageModule_nabla_atEveryPrime, m1_link_e_atEveryPrime]
      exact sub_eq_zero.mpr (hW.1 _ (m1_idem_atEveryPrime Z W 0 _))
  · have ta : ∀ y z : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC, (fun i => Z.τK σ ((y + z) i)) =
        (fun i => Z.τK σ (y i)) + fun i => Z.τK σ (z i) := fun y z => funext fun i => map_add _ _ _
    have ts : ∀ (c : LeafSeriesFractionField m Z.G.CC) (y : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC), (fun i => Z.τK σ ((c • y) i)) =
        Z.τK σ c • fun i => Z.τK σ (y i) := fun c y => funext fun i => map_mul _ _ _
    have := m1_semi (fun y => (V.mK 0 (V.J σ)).mulVec (fun i => Z.τK σ (V.na Z.B.wt 0 ((V.mK 0 V.e).mulVec y) i)) -
      (ik (MvPowerSeries.C (Z.v σ)) : LeafSeriesFractionField m Z.G.CC) •
        V.na Z.B.wt 0 ((V.mK 0 (V.J σ)).mulVec fun i => Z.τK σ ((V.mK 0 V.e).mulVec y i))) (Z.τK σ)
      (fun y z => ?_) (fun c y => ?_) (fun J => ?_) x
    · rw [hx] at this; exact sub_eq_zero.mp this
    · rw [Matrix.mulVec_add, specialised_nabla_add_atEveryPrime, ta, ta, Matrix.mulVec_add, Matrix.mulVec_add, specialised_nabla_add_atEveryPrime, smul_add]; abel
    · rw [Matrix.mulVec_smul, specialised_nabla_smul_leibniz_atEveryPrime, ta, ts, ts, ts, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, specialised_nabla_smul_leibniz_atEveryPrime, m1_T_E_atEveryPrime]
      funext I
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have he := m1_K_vec_atEveryPrime Z V V.e_mem (m1_K_single_atEveryPrime Z J)
      have hJ : entriesInSubring (levelJFunctionsAtEveryPrime Z) (V.J σ) := fun i j => (V.J_mem σ i j).1
      refine eq_zero_of_sm_eq_zero_atEveryPrime Z (fun I => sub_mem (m1_K_vec_atEveryPrime Z V hJ (fun I => m1_K_T_atEveryPrime Z σ (nabla_mem_levelFunctionFractions_atEveryPrime Z V he I)) I)
        (mul_mem (ik_mem_levelFunctionFractions_atEveryPrime Z (m1_C_mem_atEveryPrime Z _)) (nabla_mem_levelFunctionFractions_atEveryPrime Z V (m1_K_vec_atEveryPrime Z V hJ fun I => m1_K_T_atEveryPrime Z σ (he I)) I))) ?_
      rw [sm_zero_sub_atEveryPrime, sm_zero_smul_atEveryPrime, hV, m1_link_J_atEveryPrime, sm_directImageModule_nabla_atEveryPrime, sm_directImageModule_nabla_atEveryPrime, m1_link_J_atEveryPrime, m1_link_e_atEveryPrime]
      exact sub_eq_zero.mpr (hW.2 σ _ (m1_idem_atEveryPrime Z W 0 _))

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
