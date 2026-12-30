import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.LevelZeroComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.Components

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

def levelFunctionFractions : Subfield (LeafSeriesFractionField m Z.G.CC) := Subfield.closure ((levelJFunctions Z).map (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) : Set _)

theorem ik_mem_levelFunctionFractions {f : PS m Z.G.CC} (hf : f ∈ levelJFunctions Z) : ik f ∈ levelFunctionFractions Z := Subfield.subset_closure ⟨f, hf, rfl⟩

theorem m1_K_frac {x : LeafSeriesFractionField m Z.G.CC} (hx : x ∈ levelFunctionFractions Z) : ∃ f ∈ levelJFunctions Z, ∃ g ∈ levelJFunctions Z, g ≠ 0 ∧ x = ik f / ik g := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.mp hx
  rw [Subring.closure_eq] at hy hz
  obtain ⟨f, hf, rfl⟩ := hy
  obtain ⟨g, hg, rfl⟩ := hz
  rcases eq_or_ne g 0 with rfl | h
  · exact ⟨0, (levelJFunctions Z).zero_mem, 1, (levelJFunctions Z).one_mem, one_ne_zero, by simp⟩
  · exact ⟨f, hf, g, hg, h, rfl⟩

theorem euler_mem_levelFunctionFractions {x : LeafSeriesFractionField m Z.G.CC} (hx : x ∈ levelFunctionFractions Z) : EulerDerivationFractionField Z.B.wt x ∈ levelFunctionFractions Z := by
  obtain ⟨f, hf, g, hg, -, rfl⟩ := m1_K_frac Z hx
  have hE : ∀ u ∈ levelJFunctions Z, ik (WeightedEulerOperator Z.B.wt u) ∈ levelFunctionFractions Z := fun u hu => ik_mem_levelFunctionFractions Z
    (euler_mem_genericCharacterSums (m1_add Z) (zero_mem_powerDivisibleExponents (m1_add Z) _) (add_mem_powerDivisibleExponents (m1_add Z) _) _ hu)
  rw [fractionEuler_div, fractionEuler_toFraction, fractionEuler_toFraction]
  exact div_mem (sub_mem (mul_mem (hE f hf) (ik_mem_levelFunctionFractions Z hg)) (mul_mem (ik_mem_levelFunctionFractions Z hf) (hE g hg)))
    (pow_mem (ik_mem_levelFunctionFractions Z hg) 2)

theorem m1_K_T (σ : Z.Y.Γ) {x : LeafSeriesFractionField m Z.G.CC} (hx : x ∈ levelFunctionFractions Z) : Z.τK σ x ∈ levelFunctionFractions Z := by
  obtain ⟨f, hf, g, hg, -, rfl⟩ := m1_K_frac Z hx
  rw [map_div₀, Z.fieldAction_embedding, Z.fieldAction_embedding]
  exact div_mem (ik_mem_levelFunctionFractions Z (m1_T_D1 Z σ hf)) (ik_mem_levelFunctionFractions Z (m1_T_D1 Z σ hg))

theorem m1_K_uniq (x : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC) (hx : ∀ i, x i ∈ levelFunctionFractions Z) (h0 : ∑ i, ik (basisBracketSeries Z i) * x i = 0)
    (k : Fin Z.Nx) : x k = 0 := by
  classical
  choose f hf g hg hg0 e using fun i => m1_K_frac Z (hx i)
  have h1 : ∀ i, (ik (f i * ∏ j ∈ Finset.univ.erase i, g j) : LeafSeriesFractionField m Z.G.CC) = x i * ik (∏ j, g j) := fun i => by
    have := toFraction_ne_zero (hg0 i)
    rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i), e i, map_mul, map_mul]
    field_simp
  have := m1_D_uniq Z (fun i => f i * ∏ j ∈ Finset.univ.erase i, g j)
    (fun i => mul_mem (hf i) (prod_mem fun j _ => hg j)) (toFraction_injective₂ (by
      rw [map_sum, map_zero]
      rw [Finset.sum_congr rfl fun i _ => by rw [map_mul, h1, ← mul_assoc], ← Finset.sum_mul, h0, zero_mul])) k
  have h2 := h1 k
  rw [this, map_zero] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_right (toFraction_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hg0 j))

theorem eq_zero_of_sm_eq_zero {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ I, x I ∈ levelFunctionFractions Z) (h0 : Z.sm 0 x = 0) : x = 0 := by
  funext I
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective I
  refine m1_K_uniq Z (fun i => x (finProdFinEquiv (l, i))) (fun _ => hx _) ?_ i
  simpa only [sm_apply_eq_sum_basisBracketSeries, m1_F_zero, Pi.zero_apply] using congrFun h0 l

theorem m1_K_vec (W : Z.M1) {M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)}
    (hM : entriesInSubring (levelJFunctions Z) M) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ I, x I ∈ levelFunctionFractions Z) (I : Fin (Z.M.R * Z.Nx)) :
    (W.mK 0 M).mulVec x I ∈ levelFunctionFractions Z := by
  rw [Matrix.mulVec, dotProduct]
  refine sum_mem fun J _ => mul_mem ?_ (hx J)
  simp only [LeafModuleData.mK, Matrix.map_apply, specialisation_zero_eq_self]
  exact div_mem (ik_mem_levelFunctionFractions Z (hM _ _)) (pow_mem (ik_mem_levelFunctionFractions Z (m1_q_mem Z)) _)

theorem nabla_mem_levelFunctionFractions (W : Z.M1) {x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC} (hx : ∀ I, x I ∈ levelFunctionFractions Z) (I : Fin (Z.M.R * Z.Nx)) :
    W.na Z.B.wt 0 x I ∈ levelFunctionFractions Z :=
  add_mem (mul_mem (inv_mem (ik_mem_levelFunctionFractions Z (X_mem_levelJFunctions Z 0))) (euler_mem_levelFunctionFractions Z (hx I))) (m1_K_vec Z W W.A_mem hx I)

theorem m1_K_single (J I : Fin (Z.M.R * Z.Nx)) : (Pi.single J 1 : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) I ∈ levelFunctionFractions Z := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem m1_semi {F : Type} [Field F] {k : ℕ} (D : (Fin k → F) → Fin k → F) (φ : F → F)
    (ha : ∀ x y, D (x + y) = D x + D y) (hs : ∀ (c : F) x, D (c • x) = φ c • D x)
    (h0 : ∀ J, D (Pi.single J 1) = 0) (x : Fin k → F) : D x = 0 := by
  have e : x = ∑ J, x J • (Pi.single J 1 : Fin k → F) := by
    funext I; simp [Finset.sum_apply, Pi.single_apply]
  have := map_sum (AddMonoidHom.mk' D ha) (fun J => x J • (Pi.single J 1 : Fin k → F)) Finset.univ
  rw [← e] at this
  simpa [hs, h0] using this

theorem sm_zero_sub (x y : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) : Z.sm 0 (x - y) = Z.sm 0 x - Z.sm 0 y := by
  simp only [sm_eq_blockCombinationMatrix_mulVec, Matrix.mulVec_sub]
theorem sm_zero_smul (c : LeafSeriesFractionField m Z.G.CC) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) : Z.sm 0 (c • x) = c • Z.sm 0 x := by
  simp only [sm_eq_blockCombinationMatrix_mulVec, Matrix.mulVec_smul]

theorem m1_T_E (σ : Z.Y.Γ) (c : LeafSeriesFractionField m Z.G.CC) : Z.τK σ ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt c) =
    ik (MvPowerSeries.C (Z.v σ)) * ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt (Z.τK σ c)) := by
  have h1 := fractionEuler_comm_of_extends_twist Z.B.wt _ _ (Z.τK σ : LeafSeriesFractionField m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) (Z.fieldAction_embedding σ) c
  simp only [RingHom.coe_coe] at h1
  have h2 : Z.v σ = (Z.Y.ch σ (Z.B.wt 0))⁻¹ := by simp [LeafData₂.v, Gal.ch, LatticeWithFormBasis.wt]
  have h3 := map_inv₀ ((ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC).comp MvPowerSeries.C) (Z.Y.ch σ (Z.B.wt 0))
  simp only [RingHom.comp_apply] at h3
  rw [map_mul, map_inv₀, h1, fractionCoord_eq_X_zero, Z.fieldAction_embedding, Gal.act, seriesTwist_X, map_mul, h2, h3, mul_inv, mul_assoc]

theorem m1_conn (W : Z.M0) (hW : W.Conn Z.B.wt Z.τK Z.v) : (directImageModule Z W).Conn Z.B.wt Z.τK Z.v := by
  set V := directImageModule Z W with hV
  refine ⟨fun x hx => ?_, fun σ x hx => ?_⟩
  · have := m1_semi (fun y => (V.mK 0 V.e).mulVec (V.na Z.B.wt 0 ((V.mK 0 V.e).mulVec y)) -
      V.na Z.B.wt 0 ((V.mK 0 V.e).mulVec y)) id (fun y z => ?_) (fun c y => ?_) (fun J => ?_) x
    · rw [hx] at this; exact sub_eq_zero.mp this
    · simp only [Matrix.mulVec_add, specialised_nabla_add]; abel
    · have h := m1_idem Z V 0 y
      rw [LeafModuleData.In] at h
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, specialised_nabla_smul_leibniz, h, id, smul_sub]; abel
    · have hk := nabla_mem_levelFunctionFractions Z V (m1_K_vec Z V V.e_mem (m1_K_single Z J))
      refine eq_zero_of_sm_eq_zero Z (fun I => sub_mem (m1_K_vec Z V V.e_mem hk I) (hk I)) ?_
      rw [sm_zero_sub, hV, m1_link_e, sm_directImageModule_nabla, m1_link_e]
      exact sub_eq_zero.mpr (hW.1 _ (m1_idem Z W 0 _))
  · have ta : ∀ y z : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC, (fun i => Z.τK σ ((y + z) i)) =
        (fun i => Z.τK σ (y i)) + fun i => Z.τK σ (z i) := fun y z => funext fun i => map_add _ _ _
    have ts : ∀ (c : LeafSeriesFractionField m Z.G.CC) (y : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC), (fun i => Z.τK σ ((c • y) i)) =
        Z.τK σ c • fun i => Z.τK σ (y i) := fun c y => funext fun i => map_mul _ _ _
    have := m1_semi (fun y => (V.mK 0 (V.J σ)).mulVec (fun i => Z.τK σ (V.na Z.B.wt 0 ((V.mK 0 V.e).mulVec y) i)) -
      (ik (MvPowerSeries.C (Z.v σ)) : LeafSeriesFractionField m Z.G.CC) •
        V.na Z.B.wt 0 ((V.mK 0 (V.J σ)).mulVec fun i => Z.τK σ ((V.mK 0 V.e).mulVec y i))) (Z.τK σ)
      (fun y z => ?_) (fun c y => ?_) (fun J => ?_) x
    · rw [hx] at this; exact sub_eq_zero.mp this
    · rw [Matrix.mulVec_add, specialised_nabla_add, ta, ta, Matrix.mulVec_add, Matrix.mulVec_add, specialised_nabla_add, smul_add]; abel
    · rw [Matrix.mulVec_smul, specialised_nabla_smul_leibniz, ta, ts, ts, ts, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, specialised_nabla_smul_leibniz, m1_T_E]
      funext I
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have he := m1_K_vec Z V V.e_mem (m1_K_single Z J)
      have hJ : entriesInSubring (levelJFunctions Z) (V.J σ) := fun i j => (V.J_mem σ i j).1
      refine eq_zero_of_sm_eq_zero Z (fun I => sub_mem (m1_K_vec Z V hJ (fun I => m1_K_T Z σ (nabla_mem_levelFunctionFractions Z V he I)) I)
        (mul_mem (ik_mem_levelFunctionFractions Z (m1_C_mem Z _)) (nabla_mem_levelFunctionFractions Z V (m1_K_vec Z V hJ fun I => m1_K_T Z σ (he I)) I))) ?_
      rw [sm_zero_sub, sm_zero_smul, hV, m1_link_J, sm_directImageModule_nabla, sm_directImageModule_nabla, m1_link_J, m1_link_e]
      exact sub_eq_zero.mpr (hW.2 σ _ (m1_idem Z W 0 _))

theorem m1_main' : DirectImageExists p := fun _ Z W hW =>
  ⟨directImageModule Z W, m1_conn Z W hW.1, fun a x => ⟨m1_link_e Z W a x, sm_directImageModule_nabla Z W a x⟩⟩

theorem m1_main (_ : IndependenceStatement p) : DirectImageExists p := m1_main'

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
