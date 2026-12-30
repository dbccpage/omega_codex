import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.Matrices

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

def specialisationToFraction (a : Fin m → ℕ∞) : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC := (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC).comp (specializeRingHom a)

theorem m1_F_apply (a : Fin m → ℕ∞) (f : PS m Z.G.CC) : specialisationToFraction Z a f = ik (sp a f) := by
  rw [specialisationToFraction, RingHom.comp_apply, specializeRingHom_apply]

theorem m1_F_zero (f : PS m Z.G.CC) : specialisationToFraction Z 0 f = ik f := by rw [m1_F_apply, specialisation_zero_eq_self]

theorem m1_F_s (a : Fin m → ℕ∞) : specialisationToFraction Z a (MvPowerSeries.X 0) = sK m Z.G.CC := by
  rw [m1_F_apply, specialize_eq_twist, seriesTwist_X, fractionCoord_eq_X_zero]; simp [specializationFactors]

theorem m1_F_q0 (a : Fin m → ℕ∞) : specialisationToFraction Z a (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) ≠ 0 := by
  rw [m1_F_apply]
  refine toFraction_ne_zero fun h => ?_
  rw [← specializeRingHom_apply, map_sub, map_one, specializeRingHom_apply, specialisation_bracket_eq_bracket_zb, sub_eq_zero] at h
  have := congrFun (eq_zero_of_expSeries_eq_one h) 0
  simp only [zb, Fin.cons_zero, beta_prime_pow_smul_level, Pi.zero_apply] at this
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) Z.r0_ne this

theorem m1_F_q (a : Fin m → ℕ∞) :
    specialisationToFraction Z a Z.q = sK m Z.G.CC * specialisationToFraction Z a (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) := by
  rw [LeafData₂.q, map_mul, m1_F_s]

theorem m1_F_q_ne (a : Fin m → ℕ∞) : specialisationToFraction Z a Z.q ≠ 0 := by
  rw [m1_F_q]; exact mul_ne_zero sK_ne (m1_F_q0 Z a)

theorem euler_specialisation_basisBracketSeries (a : Fin m → ℕ∞) (i : Fin Z.Nx) :
    EulerDerivationFractionField Z.B.wt (specialisationToFraction Z a (basisBracketSeries Z i)) = specialisationToFraction Z a (eulerLogDerivBasis Z i) * specialisationToFraction Z a (basisBracketSeries Z i) := by
  rw [← map_mul, m1_F_apply, m1_F_apply, fractionEuler_toFraction, ← specialize_euler, basisBracketSeries, br, seriesEuler_exp_eq_mul, eulerLogDerivBasis]

section Mo
variable {Dg : Set (PS m Z.G.CC)} {k r : ℕ} (W : LeafModuleData Dg Z.q Z.Y.Γ (Z.Y.act Z.B.wt) k r)

theorem mK_eq_inv_pow_smul_map_specialisation (a : Fin m → ℕ∞) (M : Matrix (Fin k) (Fin k) (PS m Z.G.CC)) :
    W.mK a M = (specialisationToFraction Z a Z.q ^ W.N)⁻¹ • M.map (specialisationToFraction Z a) := Matrix.ext fun i j => by
  simp only [LeafModuleData.mK, Matrix.map_apply, Matrix.smul_apply, m1_F_apply, smul_eq_mul, div_eq_inv_mul]

theorem mK_add_matrix (a : Fin m → ℕ∞) (M M' : Matrix (Fin k) (Fin k) (PS m Z.G.CC)) :
    W.mK a (M + M') = W.mK a M + W.mK a M' := by
  rw [mK_eq_inv_pow_smul_map_specialisation, mK_eq_inv_pow_smul_map_specialisation, mK_eq_inv_pow_smul_map_specialisation, Matrix.map_add _ (map_add _), smul_add]

theorem m1_idem (a : Fin m → ℕ∞) (x : Fin k → LeafSeriesFractionField m Z.G.CC) : W.In a ((W.mK a W.e).mulVec x) := by
  have hq := pow_ne_zero W.N (m1_F_q_ne Z a)
  have h : (Z.q ^ W.N • W.e).map (specialisationToFraction Z a) = specialisationToFraction Z a Z.q ^ W.N • W.e.map (specialisationToFraction Z a) :=
    Matrix.ext fun i j => by simp
  rw [LeafModuleData.In, Matrix.mulVec_mulVec, mK_eq_inv_pow_smul_map_specialisation, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, W.e_idem, h,
    smul_smul _ (_ ^ _), inv_mul_cancel₀ hq, one_smul]

theorem specialised_nabla_add (a : Fin m → ℕ∞) (x y : Fin k → LeafSeriesFractionField m Z.G.CC) :
    W.na Z.B.wt a (x + y) = W.na Z.B.wt a x + W.na Z.B.wt a y := by
  funext i
  simp only [LeafModuleData.na, Pi.add_apply, fractionEuler_add, Matrix.mulVec_add]; ring

theorem specialised_nabla_smul_leibniz (a : Fin m → ℕ∞) (c : LeafSeriesFractionField m Z.G.CC) (x : Fin k → LeafSeriesFractionField m Z.G.CC) :
    W.na Z.B.wt a (c • x) = c • W.na Z.B.wt a x + ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt c) • x := by
  funext i
  simp only [LeafModuleData.na, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fractionEuler_mul, Matrix.mulVec_smul]; ring
end Mo

theorem sm_apply_eq_sum_basisBracketSeries (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) (l : Fin Z.M.R) :
    Z.sm a x l = ∑ i, specialisationToFraction Z a (basisBracketSeries Z i) * x (finProdFinEquiv (l, i)) := by
  simp only [LeafData₂.sm, m1_F_apply, basisBracketSeries, specialisation_bracket_eq_bracket_zb]

theorem sm_eq_blockCombinationMatrix_mulVec (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a x = ((blockCombinationMatrix Z.M.R (basisBracketSeries Z)).map (specialisationToFraction Z a)).mulVec x := by
  funext l
  rw [m1_S_map, m1_S_vec, sm_apply_eq_sum_basisBracketSeries]

variable (W : Z.M0)
theorem m1_link (a : Fin m → ℕ∞) {U : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)}
    {M : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC)} {S' : Matrix (Fin Z.M.R) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)}
    (h : blockCombinationMatrix Z.M.R (basisBracketSeries Z) * U = M * S') (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a (((directImageModule Z W).mK a (Z.q • U)).mulVec x) = (W.mK a M).mulVec ((S'.map (specialisationToFraction Z a)).mulVec x) := by
  have hq := m1_F_q_ne Z a
  have h1 : (Z.q • U).map (specialisationToFraction Z a) = specialisationToFraction Z a Z.q • U.map (specialisationToFraction Z a) := Matrix.ext fun i j => by simp
  have h2 : (specialisationToFraction Z a Z.q ^ (directImageModule Z W).N)⁻¹ * specialisationToFraction Z a Z.q = (specialisationToFraction Z a Z.q ^ W.N)⁻¹ := by
    change (specialisationToFraction Z a Z.q ^ (W.N + 1))⁻¹ * _ = _
    field_simp
    ring
  rw [sm_eq_blockCombinationMatrix_mulVec, mK_eq_inv_pow_smul_map_specialisation, mK_eq_inv_pow_smul_map_specialisation, h1, smul_smul, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem m1_link_e (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a (((directImageModule Z W).mK a (directImageModule Z W).e).mulVec x) = (W.mK a W.e).mulVec (Z.sm a x) := by
  rw [sm_eq_blockCombinationMatrix_mulVec Z a x]; exact m1_link Z W a (m1_S_E Z W) x

theorem m1_link_J (σ : Z.Y.Γ) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm 0 (((directImageModule Z W).mK 0 ((directImageModule Z W).J σ)).mulVec fun i => Z.τK σ (x i)) =
      (W.mK 0 (W.J σ)).mulVec fun l => Z.τK σ (Z.sm 0 x l) := by
  refine (m1_link Z W 0 (m1_S_J Z W σ) _).trans (congrArg _ (funext fun l => ?_))
  rw [m1_S_map, m1_S_map, m1_S_vec, sm_apply_eq_sum_basisBracketSeries, map_sum]
  simp only [map_mul, m1_F_zero, Z.fieldAction_embedding, m1_T_eq]

theorem sm_directImageModule_nabla (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) :
    Z.sm a ((directImageModule Z W).na Z.B.wt a x) = W.na Z.B.wt a (Z.sm a x) := by
  have hA := m1_link Z W a (m1_S_A Z W) x
  rw [← sm_eq_blockCombinationMatrix_mulVec] at hA
  have hd : ∀ I, ((directImageModule Z W).mK a (Matrix.diagonal fun I => Z.q ^ W.N * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) *
      eulerLogDerivBasis Z (finProdFinEquiv.symm I).2)).mulVec x I =
      (sK m Z.G.CC)⁻¹ * specialisationToFraction Z a (eulerLogDerivBasis Z (finProdFinEquiv.symm I).2) * x I := fun I => by
    have h1 := m1_F_q_ne Z a
    have h2 := m1_F_q0 Z a
    have h3 : sK m Z.G.CC ≠ 0 := sK_ne
    rw [mK_eq_inv_pow_smul_map_specialisation, Matrix.diagonal_map (map_zero _), Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
      map_mul, map_mul, map_pow, smul_eq_mul]
    change (specialisationToFraction Z a Z.q ^ (W.N + 1))⁻¹ * _ = _
    rw [pow_succ]
    nth_rw 2 [m1_F_q]
    generalize specialisationToFraction Z a (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) = u at h2 ⊢
    field_simp
  funext l
  have hl := congrFun hA l
  rw [LeafModuleData.na, LeafModuleData.na, Pi.add_apply, ← hl, sm_apply_eq_sum_basisBracketSeries, sm_apply_eq_sum_basisBracketSeries, sm_apply_eq_sum_basisBracketSeries, fractionEuler_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (directImageModule Z W).A = Z.q • regularRepresentationMatrix Z W.A (basisBracketSeries Z) + Matrix.diagonal fun I =>
    Z.q ^ W.N * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) * eulerLogDerivBasis Z (finProdFinEquiv.symm I).2 := rfl
  rw [e, mK_add_matrix, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, hd, fractionEuler_mul, euler_specialisation_basisBracketSeries, Equiv.symm_apply_apply]
  ring

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
