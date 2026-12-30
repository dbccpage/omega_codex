import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.LevelZeroComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.Matrices

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

def specialisationToFractionAtEveryPrime (a : Fin m → ℕ∞) : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC := (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC).comp (specializeRingHom a)

theorem m1_F_apply_atEveryPrime (a : Fin m → ℕ∞) (f : PS m Z.G.CC) : specialisationToFractionAtEveryPrime Z a f = ik (sp a f) := by
  rw [specialisationToFractionAtEveryPrime, RingHom.comp_apply, specializeRingHom_apply]

theorem m1_F_zero_atEveryPrime (f : PS m Z.G.CC) : specialisationToFractionAtEveryPrime Z 0 f = ik f := by rw [m1_F_apply_atEveryPrime, specialisation_zero_eq_self]

theorem m1_F_s_atEveryPrime (a : Fin m → ℕ∞) : specialisationToFractionAtEveryPrime Z a (MvPowerSeries.X 0) = sK m Z.G.CC := by
  rw [m1_F_apply_atEveryPrime, specialize_eq_twist, seriesTwist_X, fractionCoord_eq_X_zero]; simp [specializationFactors]

theorem m1_F_q0_atEveryPrime (a : Fin m → ℕ∞) : specialisationToFractionAtEveryPrime Z a (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) ≠ 0 := by
  rw [m1_F_apply_atEveryPrime]
  refine toFraction_ne_zero fun h => ?_
  rw [← specializeRingHom_apply, map_sub, map_one, specializeRingHom_apply, specialisation_bracket_eq_bracket_zb, sub_eq_zero] at h
  have := congrFun (eq_zero_of_expSeries_eq_one h) 0
  simp only [zb, Fin.cons_zero, beta_prime_pow_smul_level_atEveryPrime, Pi.zero_apply] at this
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) Z.r0_ne this

theorem m1_F_q_atEveryPrime (a : Fin m → ℕ∞) :
    specialisationToFractionAtEveryPrime Z a Z.q = sK m Z.G.CC * specialisationToFractionAtEveryPrime Z a (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) := by
  rw [LeafData₂AtEveryPrime.q, map_mul, m1_F_s_atEveryPrime]

theorem m1_F_q_ne_atEveryPrime (a : Fin m → ℕ∞) : specialisationToFractionAtEveryPrime Z a Z.q ≠ 0 := by
  rw [m1_F_q_atEveryPrime]; exact mul_ne_zero sK_ne (m1_F_q0_atEveryPrime Z a)

theorem euler_specialisation_basisBracketSeries_atEveryPrime (a : Fin m → ℕ∞) (i : Fin Z.Nx) :
    EulerDerivationFractionField Z.B.wt (specialisationToFractionAtEveryPrime Z a (basisBracketSeriesAtEveryPrime Z i)) = specialisationToFractionAtEveryPrime Z a (eulerLogDerivBasisAtEveryPrime Z i) * specialisationToFractionAtEveryPrime Z a (basisBracketSeriesAtEveryPrime Z i) := by
  rw [← map_mul, m1_F_apply_atEveryPrime, m1_F_apply_atEveryPrime, fractionEuler_toFraction, ← specialize_euler, basisBracketSeriesAtEveryPrime, br, seriesEuler_exp_eq_mul, eulerLogDerivBasisAtEveryPrime]

section Mo
variable {Dg : Set (PS m Z.G.CC)} {k r : ℕ} (W : LeafModuleData Dg Z.q Z.Y.Γ (Z.Y.act Z.B.wt) k r)

theorem mK_eq_inv_pow_smul_map_specialisation_atEveryPrime (a : Fin m → ℕ∞) (M : Matrix (Fin k) (Fin k) (PS m Z.G.CC)) :
    W.mK a M = (specialisationToFractionAtEveryPrime Z a Z.q ^ W.N)⁻¹ • M.map (specialisationToFractionAtEveryPrime Z a) := Matrix.ext fun i j => by
  simp only [LeafModuleData.mK, Matrix.map_apply, Matrix.smul_apply, m1_F_apply_atEveryPrime, smul_eq_mul, div_eq_inv_mul]

theorem mK_add_matrix_atEveryPrime (a : Fin m → ℕ∞) (M M' : Matrix (Fin k) (Fin k) (PS m Z.G.CC)) :
    W.mK a (M + M') = W.mK a M + W.mK a M' := by
  rw [mK_eq_inv_pow_smul_map_specialisation_atEveryPrime, mK_eq_inv_pow_smul_map_specialisation_atEveryPrime, mK_eq_inv_pow_smul_map_specialisation_atEveryPrime, Matrix.map_add _ (map_add _), smul_add]

theorem m1_idem_atEveryPrime (a : Fin m → ℕ∞) (x : Fin k → LeafSeriesFractionField m Z.G.CC) : W.In a ((W.mK a W.e).mulVec x) := by
  have hq := pow_ne_zero W.N (m1_F_q_ne_atEveryPrime Z a)
  have h : (Z.q ^ W.N • W.e).map (specialisationToFractionAtEveryPrime Z a) = specialisationToFractionAtEveryPrime Z a Z.q ^ W.N • W.e.map (specialisationToFractionAtEveryPrime Z a) :=
    Matrix.ext fun i j => by simp
  rw [LeafModuleData.In, Matrix.mulVec_mulVec, mK_eq_inv_pow_smul_map_specialisation_atEveryPrime, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, W.e_idem, h,
    smul_smul _ (_ ^ _), inv_mul_cancel₀ hq, one_smul]

theorem specialised_nabla_add_atEveryPrime (a : Fin m → ℕ∞) (x y : Fin k → LeafSeriesFractionField m Z.G.CC) :
    W.na Z.B.wt a (x + y) = W.na Z.B.wt a x + W.na Z.B.wt a y := by
  funext i
  simp only [LeafModuleData.na, Pi.add_apply, fractionEuler_add, Matrix.mulVec_add]; ring

theorem specialised_nabla_smul_leibniz_atEveryPrime (a : Fin m → ℕ∞) (c : LeafSeriesFractionField m Z.G.CC) (x : Fin k → LeafSeriesFractionField m Z.G.CC) :
    W.na Z.B.wt a (c • x) = c • W.na Z.B.wt a x + ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt c) • x := by
  funext i
  simp only [LeafModuleData.na, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fractionEuler_mul, Matrix.mulVec_smul]; ring

end Mo

theorem sm_apply_eq_sum_basisBracketSeries_atEveryPrime (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) (l : Fin Z.M.R) :
    Z.sm a x l = ∑ i, specialisationToFractionAtEveryPrime Z a (basisBracketSeriesAtEveryPrime Z i) * x (finProdFinEquiv (l, i)) := by
  simp only [LeafData₂AtEveryPrime.sm, m1_F_apply_atEveryPrime, basisBracketSeriesAtEveryPrime, specialisation_bracket_eq_bracket_zb]

theorem sm_eq_blockCombinationMatrix_mulVec_atEveryPrime (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a x = ((blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z)).map (specialisationToFractionAtEveryPrime Z a)).mulVec x := by
  funext l
  rw [m1_S_map, m1_S_vec, sm_apply_eq_sum_basisBracketSeries_atEveryPrime]
variable (W : Z.M0)

theorem m1_link_atEveryPrime (a : Fin m → ℕ∞) {U : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)}
    {M : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC)} {S' : Matrix (Fin Z.M.R) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)}
    (h : blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) * U = M * S') (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a (((directImageModuleAtEveryPrime Z W).mK a (Z.q • U)).mulVec x) = (W.mK a M).mulVec ((S'.map (specialisationToFractionAtEveryPrime Z a)).mulVec x) := by
  have hq := m1_F_q_ne_atEveryPrime Z a
  have h1 : (Z.q • U).map (specialisationToFractionAtEveryPrime Z a) = specialisationToFractionAtEveryPrime Z a Z.q • U.map (specialisationToFractionAtEveryPrime Z a) := Matrix.ext fun i j => by simp
  have h2 : (specialisationToFractionAtEveryPrime Z a Z.q ^ (directImageModuleAtEveryPrime Z W).N)⁻¹ * specialisationToFractionAtEveryPrime Z a Z.q = (specialisationToFractionAtEveryPrime Z a Z.q ^ W.N)⁻¹ := by
    change (specialisationToFractionAtEveryPrime Z a Z.q ^ (W.N + 1))⁻¹ * _ = _
    field_simp
    ring
  rw [sm_eq_blockCombinationMatrix_mulVec_atEveryPrime, mK_eq_inv_pow_smul_map_specialisation_atEveryPrime, mK_eq_inv_pow_smul_map_specialisation_atEveryPrime, h1, smul_smul, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem m1_link_e_atEveryPrime (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a (((directImageModuleAtEveryPrime Z W).mK a (directImageModuleAtEveryPrime Z W).e).mulVec x) = (W.mK a W.e).mulVec (Z.sm a x) := by
  rw [sm_eq_blockCombinationMatrix_mulVec_atEveryPrime Z a x]; exact m1_link_atEveryPrime Z W a (m1_S_E_atEveryPrime Z W) x

theorem m1_link_J_atEveryPrime (σ : Z.Y.Γ) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm 0 (((directImageModuleAtEveryPrime Z W).mK 0 ((directImageModuleAtEveryPrime Z W).J σ)).mulVec fun i => Z.τK σ (x i)) =
      (W.mK 0 (W.J σ)).mulVec fun l => Z.τK σ (Z.sm 0 x l) := by
  refine (m1_link_atEveryPrime Z W 0 (m1_S_J_atEveryPrime Z W σ) _).trans (congrArg _ (funext fun l => ?_))
  rw [m1_S_map, m1_S_map, m1_S_vec, sm_apply_eq_sum_basisBracketSeries_atEveryPrime, map_sum]
  simp only [map_mul, m1_F_zero_atEveryPrime, Z.fieldAction_embedding, m1_T_eq_atEveryPrime]

theorem sm_directImageModule_nabla_atEveryPrime (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a ((directImageModuleAtEveryPrime Z W).na Z.B.wt a x) = W.na Z.B.wt a (Z.sm a x) := by
  have hA := m1_link_atEveryPrime Z W a (m1_S_A_atEveryPrime Z W) x
  rw [← sm_eq_blockCombinationMatrix_mulVec_atEveryPrime] at hA
  have hd : ∀ I, ((directImageModuleAtEveryPrime Z W).mK a (Matrix.diagonal fun I => Z.q ^ W.N * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) *
      eulerLogDerivBasisAtEveryPrime Z (finProdFinEquiv.symm I).2)).mulVec x I =
      (sK m Z.G.CC)⁻¹ * specialisationToFractionAtEveryPrime Z a (eulerLogDerivBasisAtEveryPrime Z (finProdFinEquiv.symm I).2) * x I := fun I => by
    have h1 := m1_F_q_ne_atEveryPrime Z a
    have h2 := m1_F_q0_atEveryPrime Z a
    have h3 : sK m Z.G.CC ≠ 0 := sK_ne
    rw [mK_eq_inv_pow_smul_map_specialisation_atEveryPrime, Matrix.diagonal_map (map_zero _), Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
      map_mul, map_mul, map_pow, smul_eq_mul]
    change (specialisationToFractionAtEveryPrime Z a Z.q ^ (W.N + 1))⁻¹ * _ = _
    rw [pow_succ]
    nth_rw 2 [m1_F_q_atEveryPrime]
    generalize specialisationToFractionAtEveryPrime Z a (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) = u at h2 ⊢
    field_simp
  funext l
  have hl := congrFun hA l
  rw [LeafModuleData.na, LeafModuleData.na, Pi.add_apply, ← hl, sm_apply_eq_sum_basisBracketSeries_atEveryPrime, sm_apply_eq_sum_basisBracketSeries_atEveryPrime, sm_apply_eq_sum_basisBracketSeries_atEveryPrime, fractionEuler_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (directImageModuleAtEveryPrime Z W).A = Z.q • regularRepresentationMatrixAtEveryPrime Z W.A (basisBracketSeriesAtEveryPrime Z) + Matrix.diagonal fun I =>
    Z.q ^ W.N * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) * eulerLogDerivBasisAtEveryPrime Z (finProdFinEquiv.symm I).2 := rfl
  rw [e, mK_add_matrix_atEveryPrime, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, hd, fractionEuler_mul, euler_specialisation_basisBracketSeries_atEveryPrime, Equiv.symm_apply_apply]
  ring

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
