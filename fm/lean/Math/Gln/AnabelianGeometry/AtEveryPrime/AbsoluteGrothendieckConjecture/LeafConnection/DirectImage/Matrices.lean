import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.Matrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.RegularRepresentation

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

def galoisTwistSeriesAtEveryPrime (σ : Z.Y.Γ) : PS m Z.G.CC →+* PS m Z.G.CC :=
  seriesTwistRingHom (MulSemiringAction.toRingHom Z.Y.Γ Z.G.CC σ) fun i => Z.Y.ch σ (Z.B.wt i)

theorem m1_T_eq_atEveryPrime (σ : Z.Y.Γ) : Z.Y.act Z.B.wt σ = galoisTwistSeriesAtEveryPrime Z σ := rfl

theorem m1_T_D0_atEveryPrime (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ levelZeroFunctionsAtEveryPrime Z) : galoisTwistSeriesAtEveryPrime Z σ f ∈ levelZeroFunctionsAtEveryPrime Z :=
  twist_mem_genericCharacterSums (A' := Set.univ) (m1_add_atEveryPrime Z) trivial (fun _ _ _ _ => trivial) _ (Z.Y.isom σ) _ (fun _ => norm_galois_character_eq_one Z.Y σ _)
    (fun a _ => ⟨_, trivial, fun i => (Z.eqv σ i a).symm⟩) hf

theorem m1_T_D1_atEveryPrime (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ levelJFunctionsAtEveryPrime Z) : galoisTwistSeriesAtEveryPrime Z σ f ∈ levelJFunctionsAtEveryPrime Z := by
  refine twist_mem_genericCharacterSums (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) _ (Z.Y.isom σ) _
    (fun _ => norm_galois_character_eq_one Z.Y σ _) (fun a ha => ⟨_, ?_, fun i => (Z.eqv σ i a).symm⟩) hf
  obtain ⟨a', ha⟩ := ha
  refine ⟨acZ p Z.M.act (Z.Y.res σ) a', (Z.eqv σ 0 a).trans ?_⟩
  have e := Z.eqv σ 0 a'
  change Z.β 0 _ = _ * σ • Z.β 0 a' at e
  change _ * σ • Z.β 0 a = _
  have hp : σ • ((p : Z.G.CC) ^ Z.j) = (p : Z.G.CC) ^ Z.j := by
    simpa only [map_pow, map_natCast] using
      (MulSemiringAction.toRingHom_apply Z.Y.Γ Z.G.CC σ ((p : Z.G.CC) ^ Z.j)).symm
  rw [e, ha, smul_mul', hp]; ring

theorem m1_T_X_atEveryPrime (σ : Z.Y.Γ) (i : Fin Z.Nx) : galoisTwistSeriesAtEveryPrime Z σ (galoisTwistSeriesAtEveryPrime Z σ⁻¹ (basisBracketSeriesAtEveryPrime Z i)) = basisBracketSeriesAtEveryPrime Z i := by
  simp only [galoisTwistSeriesAtEveryPrime, seriesTwistRingHom_apply, basisBracketSeriesAtEveryPrime, br, twist_expSeries, MulSemiringAction.toRingHom_apply]
  congr 1
  funext k
  rw [smul_mul', smul_inv_smul, ← mul_assoc, character_mul_smul_character_inv, one_mul]

theorem m1_In_T_atEveryPrime {κ κ' : Type} (σ : Z.Y.Γ) {M : Matrix κ κ' (PS m Z.G.CC)} (h : entriesInSubring (levelJFunctionsAtEveryPrime Z) M) :
    entriesInSubring (levelJFunctionsAtEveryPrime Z) (M.map (galoisTwistSeriesAtEveryPrime Z σ)) := fun i j => m1_T_D1_atEveryPrime Z σ (h i j)

theorem m1_q0_mem_atEveryPrime : br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1 ∈ levelJFunctionsAtEveryPrime Z :=
  (levelJFunctionsAtEveryPrime Z).sub_mem (character_mem_genericCharacterSums (prime_pow_smul_mem_powerDivisibleExponents_atEveryPrime Z _)) (levelJFunctionsAtEveryPrime Z).one_mem

theorem X_mem_levelJFunctions_atEveryPrime (i : Fin (m + 1)) : (MvPowerSeries.X i : PS m Z.G.CC) ∈ levelJFunctionsAtEveryPrime Z :=
  X_mem_genericCharacterSums (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) i

theorem m1_C_mem_atEveryPrime (c : Z.G.CC) : (MvPowerSeries.C c : PS m Z.G.CC) ∈ levelJFunctionsAtEveryPrime Z :=
  C_mem_genericCharacterSums (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) c

theorem m1_q_mem_atEveryPrime : Z.q ∈ levelJFunctionsAtEveryPrime Z := (levelJFunctionsAtEveryPrime Z).mul_mem (X_mem_levelJFunctions_atEveryPrime Z 0) (m1_q0_mem_atEveryPrime Z)
variable (R : ℕ)

def galoisBasisComponentMatrixAtEveryPrime (σ : Z.Y.Γ) : Matrix (Fin (R * Z.Nx)) (Fin (R * Z.Nx)) (PS m Z.G.CC) :=
  regularRepresentationMatrixAtEveryPrime Z 1 fun i => galoisTwistSeriesAtEveryPrime Z σ (basisBracketSeriesAtEveryPrime Z i)

theorem m1_P_mem_atEveryPrime (σ : Z.Y.Γ) : entriesInSubring (levelJFunctionsAtEveryPrime Z) (galoisBasisComponentMatrixAtEveryPrime Z R σ) :=
  m1_U_mem_atEveryPrime Z m1_In_one fun i => m1_T_D0_atEveryPrime Z σ (m1_X_mem_atEveryPrime Z i)

theorem m1_S_P_atEveryPrime (σ : Z.Y.Γ) : blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z) * galoisBasisComponentMatrixAtEveryPrime Z R σ = (blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) := by
  rw [galoisBasisComponentMatrixAtEveryPrime, m1_S_U_atEveryPrime Z m1_In_one fun i => m1_T_D0_atEveryPrime Z σ (m1_X_mem_atEveryPrime Z i), Matrix.one_mul, m1_S_map]

theorem m1_S_P_atEveryPrime' (σ : Z.Y.Γ) :
    (blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) * (galoisBasisComponentMatrixAtEveryPrime Z R σ⁻¹).map (galoisTwistSeriesAtEveryPrime Z σ) = blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z) := by
  rw [← Matrix.map_mul, m1_S_P_atEveryPrime, m1_S_map, m1_S_map]
  simp only [m1_T_X_atEveryPrime]

theorem m1_P_inv_atEveryPrime (σ : Z.Y.Γ) : (galoisBasisComponentMatrixAtEveryPrime Z R σ⁻¹).map (galoisTwistSeriesAtEveryPrime Z σ) * galoisBasisComponentMatrixAtEveryPrime Z R σ = 1 := by
  refine mul_eq_one_comm.mp (m1_S_inj_atEveryPrime Z (m1_In_mul (m1_P_mem_atEveryPrime Z R σ) (m1_In_T_atEveryPrime Z σ (m1_P_mem_atEveryPrime Z R σ⁻¹))) m1_In_one ?_)
  rw [← Matrix.mul_assoc, m1_S_P_atEveryPrime, m1_S_P_atEveryPrime', Matrix.mul_one]
variable {R}

theorem m1_ST_inj_atEveryPrime (σ : Z.Y.Γ) {M M' : Matrix (Fin (R * Z.Nx)) (Fin (R * Z.Nx)) (PS m Z.G.CC)}
    (hM : entriesInSubring (levelJFunctionsAtEveryPrime Z) M) (hM' : entriesInSubring (levelJFunctionsAtEveryPrime Z) M')
    (e : (blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) * M = (blockCombinationMatrix R (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) * M') : M = M' := by
  rw [← m1_S_P_atEveryPrime, Matrix.mul_assoc, Matrix.mul_assoc] at e
  have := congrArg (fun N => (galoisBasisComponentMatrixAtEveryPrime Z R σ⁻¹).map (galoisTwistSeriesAtEveryPrime Z σ) * N)
    (m1_S_inj_atEveryPrime Z (m1_In_mul (m1_P_mem_atEveryPrime Z R σ) hM) (m1_In_mul (m1_P_mem_atEveryPrime Z R σ) hM') e)
  simpa only [← Matrix.mul_assoc, m1_P_inv_atEveryPrime, Matrix.one_mul] using this

def eulerLogDerivBasisAtEveryPrime (i : Fin Z.Nx) : PS m Z.G.CC :=
  ∑ k, MvPowerSeries.C ((Z.B.wt k : Z.G.CC) * Z.β k (Z.ξ i)) * MvPowerSeries.X k

theorem m1_L_mem_atEveryPrime (i : Fin Z.Nx) : eulerLogDerivBasisAtEveryPrime Z i ∈ levelJFunctionsAtEveryPrime Z :=
  (levelJFunctionsAtEveryPrime Z).sum_mem fun k _ => (levelJFunctionsAtEveryPrime Z).mul_mem (m1_C_mem_atEveryPrime Z _) (X_mem_levelJFunctions_atEveryPrime Z k)
variable (W : Z.M0)

theorem m1_E_mem_atEveryPrime : entriesInSubring (levelJFunctionsAtEveryPrime Z) (regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z)) := m1_U_mem_atEveryPrime Z W.e_mem (m1_X_mem_atEveryPrime Z)

theorem m1_S_E_atEveryPrime : blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) * regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z) = W.e * blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) := m1_S_U_atEveryPrime Z W.e_mem (m1_X_mem_atEveryPrime Z)

theorem m1_A_mem_atEveryPrime : entriesInSubring (levelJFunctionsAtEveryPrime Z) (regularRepresentationMatrixAtEveryPrime Z W.A (basisBracketSeriesAtEveryPrime Z)) := m1_U_mem_atEveryPrime Z W.A_mem (m1_X_mem_atEveryPrime Z)

theorem m1_S_A_atEveryPrime : blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) * regularRepresentationMatrixAtEveryPrime Z W.A (basisBracketSeriesAtEveryPrime Z) = W.A * blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) := m1_S_U_atEveryPrime Z W.A_mem (m1_X_mem_atEveryPrime Z)

theorem m1_J_mem_atEveryPrime (σ : Z.Y.Γ) : entriesInSubring (levelJFunctionsAtEveryPrime Z) (regularRepresentationMatrixAtEveryPrime Z (W.J σ) fun i => galoisTwistSeriesAtEveryPrime Z σ (basisBracketSeriesAtEveryPrime Z i)) :=
  m1_U_mem_atEveryPrime Z (fun i j => (W.J_mem σ i j).1) fun i => m1_T_D0_atEveryPrime Z σ (m1_X_mem_atEveryPrime Z i)

theorem m1_S_J_atEveryPrime (σ : Z.Y.Γ) : blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) * (regularRepresentationMatrixAtEveryPrime Z (W.J σ) fun i => galoisTwistSeriesAtEveryPrime Z σ (basisBracketSeriesAtEveryPrime Z i)) =
    W.J σ * (blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) := by
  rw [m1_S_U_atEveryPrime Z (fun i j => (W.J_mem σ i j).1) fun i => m1_T_D0_atEveryPrime Z σ (m1_X_mem_atEveryPrime Z i), m1_S_map]

theorem m1_J'_mem_atEveryPrime (σ : Z.Y.Γ) : entriesInSubring (levelJFunctionsAtEveryPrime Z) (regularRepresentationMatrixAtEveryPrime Z (W.J' σ) (basisBracketSeriesAtEveryPrime Z)) :=
  m1_U_mem_atEveryPrime Z (fun i j => (W.J_mem σ i j).2) (m1_X_mem_atEveryPrime Z)

theorem m1_S_J_atEveryPrime' (σ : Z.Y.Γ) : blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) * regularRepresentationMatrixAtEveryPrime Z (W.J' σ) (basisBracketSeriesAtEveryPrime Z) = W.J' σ * blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z) :=
  m1_S_U_atEveryPrime Z (fun i j => (W.J_mem σ i j).2) (m1_X_mem_atEveryPrime Z)

theorem galoisTwistSeries_map_eq_mul_blockCombination_atEveryPrime (σ : Z.Y.Γ) : (blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) * (regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) =
    W.e.map (galoisTwistSeriesAtEveryPrime Z σ) * (blockCombinationMatrix Z.M.R (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, m1_S_E_atEveryPrime]

theorem m1_map_smul_atEveryPrime {κ κ' : Type} (φ : PS m Z.G.CC →+* PS m Z.G.CC) (c : PS m Z.G.CC)
    (M : Matrix κ κ' (PS m Z.G.CC)) : (c • M).map φ = φ c • M.map φ :=
  Matrix.ext fun i j => by simp

def directImageModuleAtEveryPrime : Z.M1 where
  N := W.N + 1
  e := Z.q • regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z)
  A := Z.q • regularRepresentationMatrixAtEveryPrime Z W.A (basisBracketSeriesAtEveryPrime Z) + Matrix.diagonal fun I =>
    Z.q ^ W.N * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) * eulerLogDerivBasisAtEveryPrime Z (finProdFinEquiv.symm I).2
  e_mem := m1_In_smul (m1_q_mem_atEveryPrime Z) (m1_E_mem_atEveryPrime Z W)
  A_mem i j := by
    refine (levelJFunctionsAtEveryPrime Z).add_mem (m1_In_smul (m1_q_mem_atEveryPrime Z) (m1_A_mem_atEveryPrime Z W) i j) ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact (levelJFunctionsAtEveryPrime Z).mul_mem ((levelJFunctionsAtEveryPrime Z).mul_mem ((levelJFunctionsAtEveryPrime Z).pow_mem (m1_q_mem_atEveryPrime Z) _) (m1_q0_mem_atEveryPrime Z)) (m1_L_mem_atEveryPrime Z _)
    · exact (levelJFunctionsAtEveryPrime Z).zero_mem
  e_idem := by
    have : regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z) * regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z) = Z.q ^ W.N • regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z) :=
      m1_S_inj_atEveryPrime Z (m1_In_mul (m1_E_mem_atEveryPrime Z W) (m1_E_mem_atEveryPrime Z W))
        (m1_In_smul ((levelJFunctionsAtEveryPrime Z).pow_mem (m1_q_mem_atEveryPrime Z) _) (m1_E_mem_atEveryPrime Z W)) (by
          rw [← Matrix.mul_assoc, m1_S_E_atEveryPrime, Matrix.mul_assoc, m1_S_E_atEveryPrime, ← Matrix.mul_assoc, W.e_idem, Matrix.mul_smul,
            m1_S_E_atEveryPrime, Matrix.smul_mul])
    rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  e_tr := by
    rw [Matrix.trace_smul, m1_U_trace_atEveryPrime Z W.e_mem (by
      rw [W.e_tr]; exact (levelJFunctionsAtEveryPrime Z).mul_mem (natCast_mem _ _) ((levelJFunctionsAtEveryPrime Z).pow_mem (m1_q_mem_atEveryPrime Z) _)), W.e_tr, smul_eq_mul]
    push_cast; ring
  J σ := Z.q • regularRepresentationMatrixAtEveryPrime Z (W.J σ) fun i => galoisTwistSeriesAtEveryPrime Z σ (basisBracketSeriesAtEveryPrime Z i)
  J' σ := galoisTwistSeriesAtEveryPrime Z σ Z.q • ((galoisBasisComponentMatrixAtEveryPrime Z Z.M.R σ⁻¹).map (galoisTwistSeriesAtEveryPrime Z σ) * regularRepresentationMatrixAtEveryPrime Z (W.J' σ) (basisBracketSeriesAtEveryPrime Z))
  J_mem σ i j := ⟨m1_In_smul (m1_q_mem_atEveryPrime Z) (m1_J_mem_atEveryPrime Z W σ) i j, m1_In_smul (m1_T_D1_atEveryPrime Z σ (m1_q_mem_atEveryPrime Z))
    (m1_In_mul (m1_In_T_atEveryPrime Z σ (m1_P_mem_atEveryPrime Z _ _)) (m1_J'_mem_atEveryPrime Z W σ)) i j⟩
  J_e σ := by
    have h := W.J_e σ
    rw [m1_T_eq_atEveryPrime] at h ⊢
    have : regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z) * (regularRepresentationMatrixAtEveryPrime Z (W.J σ) fun i => galoisTwistSeriesAtEveryPrime Z σ (basisBracketSeriesAtEveryPrime Z i)) * (regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) =
        Z.q ^ W.N • ((regularRepresentationMatrixAtEveryPrime Z (W.J σ) fun i => galoisTwistSeriesAtEveryPrime Z σ (basisBracketSeriesAtEveryPrime Z i)) * (regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ)) :=
      m1_S_inj_atEveryPrime Z (m1_In_mul (m1_In_mul (m1_E_mem_atEveryPrime Z W) (m1_J_mem_atEveryPrime Z W σ)) (m1_In_T_atEveryPrime Z σ (m1_E_mem_atEveryPrime Z W)))
        (m1_In_smul ((levelJFunctionsAtEveryPrime Z).pow_mem (m1_q_mem_atEveryPrime Z) _) (m1_In_mul (m1_J_mem_atEveryPrime Z W σ) (m1_In_T_atEveryPrime Z σ (m1_E_mem_atEveryPrime Z W)))) (by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, m1_S_E_atEveryPrime, m1_S_J_atEveryPrime,
            Matrix.mul_assoc W.e, m1_S_J_atEveryPrime, ← Matrix.mul_assoc, Matrix.mul_assoc (W.e * W.J σ), Matrix.mul_assoc (W.J σ),
            galoisTwistSeries_map_eq_mul_blockCombination_atEveryPrime, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul])
    simp only [m1_map_smul_atEveryPrime, Matrix.smul_mul, Matrix.mul_smul, this, smul_smul]
    congr 1; ring
  J_inv σ := by
    obtain ⟨M, h⟩ := W.J_inv σ
    rw [m1_T_eq_atEveryPrime] at h ⊢
    have : (galoisBasisComponentMatrixAtEveryPrime Z Z.M.R σ⁻¹).map (galoisTwistSeriesAtEveryPrime Z σ) * regularRepresentationMatrixAtEveryPrime Z (W.J' σ) (basisBracketSeriesAtEveryPrime Z) * (regularRepresentationMatrixAtEveryPrime Z (W.J σ) fun i => galoisTwistSeriesAtEveryPrime Z σ (basisBracketSeriesAtEveryPrime Z i)) *
        (regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) = (Z.q * galoisTwistSeriesAtEveryPrime Z σ Z.q) ^ M • (regularRepresentationMatrixAtEveryPrime Z W.e (basisBracketSeriesAtEveryPrime Z)).map (galoisTwistSeriesAtEveryPrime Z σ) :=
      m1_ST_inj_atEveryPrime Z σ (m1_In_mul (m1_In_mul (m1_In_mul (m1_In_T_atEveryPrime Z σ (m1_P_mem_atEveryPrime Z _ _)) (m1_J'_mem_atEveryPrime Z W σ))
        (m1_J_mem_atEveryPrime Z W σ)) (m1_In_T_atEveryPrime Z σ (m1_E_mem_atEveryPrime Z W)))
        (m1_In_smul ((levelJFunctionsAtEveryPrime Z).pow_mem ((levelJFunctionsAtEveryPrime Z).mul_mem (m1_q_mem_atEveryPrime Z) (m1_T_D1_atEveryPrime Z σ (m1_q_mem_atEveryPrime Z))) _)
          (m1_In_T_atEveryPrime Z σ (m1_E_mem_atEveryPrime Z W))) (by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, m1_S_P_atEveryPrime', m1_S_J_atEveryPrime',
            Matrix.mul_assoc (W.J' σ), m1_S_J_atEveryPrime, ← Matrix.mul_assoc, Matrix.mul_assoc (W.J' σ * W.J σ),
            galoisTwistSeries_map_eq_mul_blockCombination_atEveryPrime, ← Matrix.mul_assoc, h, Matrix.smul_mul])
    refine ⟨M + 1, ?_⟩
    simp only [m1_map_smul_atEveryPrime, Matrix.smul_mul, Matrix.mul_smul, this, smul_smul]
    congr 1; ring

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
