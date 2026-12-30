import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.RegularRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section Ch
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {G : GaussField₂ p g} {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0)

theorem norm_galois_character_eq_one (σ : Y.Γ) (w : ℤ) : ‖Y.ch σ w‖ = 1 := by
  unfold Gal.ch
  rw [norm_zpow, G.io_norm, AbsoluteGrothendieck.W71.Ch.norm_chi_eq_one, one_zpow]

theorem character_mul_smul_character_inv (σ : Y.Γ) (w : ℤ) : Y.ch σ w * σ • Y.ch σ⁻¹ w = 1 := by
  have h1 : σ • G.io (chi p ((Y.res σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) =
      G.io (chi p ((Y.res σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) := by
    rw [Y.galoisEmbeddingEquivariant]
    exact congrArg G.io (padicAbsGalois_subgroup_smul_algebraMap (padicInertiaSubgroup p) (Y.res σ) _)
  have h2 := map_zpow₀ (MulSemiringAction.toRingHom Y.Γ G.CC σ)
    (G.io (chi p ((Y.res σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) w
  simp only [MulSemiringAction.toRingHom_apply] at h2
  unfold Gal.ch
  rw [h2, h1, ← mul_zpow, ← map_mul]
  unfold chi
  rw [← map_mul, ← Units.val_mul, ← map_mul, ← Subgroup.coe_mul, ← map_mul]
  simp
end Ch

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

def galoisTwistSeries (σ : Z.Y.Γ) : PS m Z.G.CC →+* PS m Z.G.CC :=
  seriesTwistRingHom (MulSemiringAction.toRingHom Z.Y.Γ Z.G.CC σ) fun i => Z.Y.ch σ (Z.B.wt i)

theorem m1_T_eq (σ : Z.Y.Γ) : Z.Y.act Z.B.wt σ = galoisTwistSeries Z σ := rfl

theorem m1_T_D0 (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ levelZeroFunctions Z) : galoisTwistSeries Z σ f ∈ levelZeroFunctions Z :=
  twist_mem_genericCharacterSums (A' := Set.univ) (m1_add Z) trivial (fun _ _ _ _ => trivial) _ (Z.Y.isom σ) _ (fun _ => norm_galois_character_eq_one Z.Y σ _)
    (fun a _ => ⟨_, trivial, fun i => (Z.eqv σ i a).symm⟩) hf

theorem m1_T_D1 (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ levelJFunctions Z) : galoisTwistSeries Z σ f ∈ levelJFunctions Z := by
  refine twist_mem_genericCharacterSums (m1_add Z) (zero_mem_powerDivisibleExponents (m1_add Z) _) (add_mem_powerDivisibleExponents (m1_add Z) _) _ (Z.Y.isom σ) _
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

theorem m1_T_X (σ : Z.Y.Γ) (i : Fin Z.Nx) : galoisTwistSeries Z σ (galoisTwistSeries Z σ⁻¹ (basisBracketSeries Z i)) = basisBracketSeries Z i := by
  simp only [galoisTwistSeries, seriesTwistRingHom_apply, basisBracketSeries, br, twist_expSeries, MulSemiringAction.toRingHom_apply]
  congr 1
  funext k
  rw [smul_mul', smul_inv_smul, ← mul_assoc, character_mul_smul_character_inv, one_mul]

theorem m1_In_T {κ κ' : Type} (σ : Z.Y.Γ) {M : Matrix κ κ' (PS m Z.G.CC)} (h : entriesInSubring (levelJFunctions Z) M) :
    entriesInSubring (levelJFunctions Z) (M.map (galoisTwistSeries Z σ)) := fun i j => m1_T_D1 Z σ (h i j)

theorem m1_q0_mem : br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1 ∈ levelJFunctions Z :=
  (levelJFunctions Z).sub_mem (character_mem_genericCharacterSums (prime_pow_smul_mem_powerDivisibleExponents Z _)) (levelJFunctions Z).one_mem
theorem X_mem_levelJFunctions (i : Fin (m + 1)) : (MvPowerSeries.X i : PS m Z.G.CC) ∈ levelJFunctions Z :=
  X_mem_genericCharacterSums (m1_add Z) (zero_mem_powerDivisibleExponents (m1_add Z) _) i
theorem m1_C_mem (c : Z.G.CC) : (MvPowerSeries.C c : PS m Z.G.CC) ∈ levelJFunctions Z :=
  C_mem_genericCharacterSums (m1_add Z) (zero_mem_powerDivisibleExponents (m1_add Z) _) c
theorem m1_q_mem : Z.q ∈ levelJFunctions Z := (levelJFunctions Z).mul_mem (X_mem_levelJFunctions Z 0) (m1_q0_mem Z)

variable (R : ℕ)
def galoisBasisComponentMatrix (σ : Z.Y.Γ) : Matrix (Fin (R * Z.Nx)) (Fin (R * Z.Nx)) (PS m Z.G.CC) :=
  regularRepresentationMatrix Z 1 fun i => galoisTwistSeries Z σ (basisBracketSeries Z i)

theorem m1_P_mem (σ : Z.Y.Γ) : entriesInSubring (levelJFunctions Z) (galoisBasisComponentMatrix Z R σ) :=
  m1_U_mem Z m1_In_one fun i => m1_T_D0 Z σ (m1_X_mem Z i)

theorem m1_S_P (σ : Z.Y.Γ) : blockCombinationMatrix R (basisBracketSeries Z) * galoisBasisComponentMatrix Z R σ = (blockCombinationMatrix R (basisBracketSeries Z)).map (galoisTwistSeries Z σ) := by
  rw [galoisBasisComponentMatrix, m1_S_U Z m1_In_one fun i => m1_T_D0 Z σ (m1_X_mem Z i), Matrix.one_mul, m1_S_map]

theorem m1_S_P' (σ : Z.Y.Γ) :
    (blockCombinationMatrix R (basisBracketSeries Z)).map (galoisTwistSeries Z σ) * (galoisBasisComponentMatrix Z R σ⁻¹).map (galoisTwistSeries Z σ) = blockCombinationMatrix R (basisBracketSeries Z) := by
  rw [← Matrix.map_mul, m1_S_P, m1_S_map, m1_S_map]
  simp only [m1_T_X]

theorem m1_P_inv (σ : Z.Y.Γ) : (galoisBasisComponentMatrix Z R σ⁻¹).map (galoisTwistSeries Z σ) * galoisBasisComponentMatrix Z R σ = 1 := by
  refine mul_eq_one_comm.mp (m1_S_inj Z (m1_In_mul (m1_P_mem Z R σ) (m1_In_T Z σ (m1_P_mem Z R σ⁻¹))) m1_In_one ?_)
  rw [← Matrix.mul_assoc, m1_S_P, m1_S_P', Matrix.mul_one]

variable {R}
theorem m1_ST_inj (σ : Z.Y.Γ) {M M' : Matrix (Fin (R * Z.Nx)) (Fin (R * Z.Nx)) (PS m Z.G.CC)}
    (hM : entriesInSubring (levelJFunctions Z) M) (hM' : entriesInSubring (levelJFunctions Z) M')
    (e : (blockCombinationMatrix R (basisBracketSeries Z)).map (galoisTwistSeries Z σ) * M = (blockCombinationMatrix R (basisBracketSeries Z)).map (galoisTwistSeries Z σ) * M') : M = M' := by
  rw [← m1_S_P, Matrix.mul_assoc, Matrix.mul_assoc] at e
  have := congrArg (fun N => (galoisBasisComponentMatrix Z R σ⁻¹).map (galoisTwistSeries Z σ) * N)
    (m1_S_inj Z (m1_In_mul (m1_P_mem Z R σ) hM) (m1_In_mul (m1_P_mem Z R σ) hM') e)
  simpa only [← Matrix.mul_assoc, m1_P_inv, Matrix.one_mul] using this

def eulerLogDerivBasis (i : Fin Z.Nx) : PS m Z.G.CC :=
  ∑ k, MvPowerSeries.C ((Z.B.wt k : Z.G.CC) * Z.β k (Z.ξ i)) * MvPowerSeries.X k

theorem m1_L_mem (i : Fin Z.Nx) : eulerLogDerivBasis Z i ∈ levelJFunctions Z :=
  (levelJFunctions Z).sum_mem fun k _ => (levelJFunctions Z).mul_mem (m1_C_mem Z _) (X_mem_levelJFunctions Z k)

variable (W : Z.M0)
theorem m1_E_mem : entriesInSubring (levelJFunctions Z) (regularRepresentationMatrix Z W.e (basisBracketSeries Z)) := m1_U_mem Z W.e_mem (m1_X_mem Z)
theorem m1_S_E : blockCombinationMatrix Z.M.R (basisBracketSeries Z) * regularRepresentationMatrix Z W.e (basisBracketSeries Z) = W.e * blockCombinationMatrix Z.M.R (basisBracketSeries Z) := m1_S_U Z W.e_mem (m1_X_mem Z)
theorem m1_A_mem : entriesInSubring (levelJFunctions Z) (regularRepresentationMatrix Z W.A (basisBracketSeries Z)) := m1_U_mem Z W.A_mem (m1_X_mem Z)
theorem m1_S_A : blockCombinationMatrix Z.M.R (basisBracketSeries Z) * regularRepresentationMatrix Z W.A (basisBracketSeries Z) = W.A * blockCombinationMatrix Z.M.R (basisBracketSeries Z) := m1_S_U Z W.A_mem (m1_X_mem Z)
theorem m1_J_mem (σ : Z.Y.Γ) : entriesInSubring (levelJFunctions Z) (regularRepresentationMatrix Z (W.J σ) fun i => galoisTwistSeries Z σ (basisBracketSeries Z i)) :=
  m1_U_mem Z (fun i j => (W.J_mem σ i j).1) fun i => m1_T_D0 Z σ (m1_X_mem Z i)
theorem m1_S_J (σ : Z.Y.Γ) : blockCombinationMatrix Z.M.R (basisBracketSeries Z) * (regularRepresentationMatrix Z (W.J σ) fun i => galoisTwistSeries Z σ (basisBracketSeries Z i)) =
    W.J σ * (blockCombinationMatrix Z.M.R (basisBracketSeries Z)).map (galoisTwistSeries Z σ) := by
  rw [m1_S_U Z (fun i j => (W.J_mem σ i j).1) fun i => m1_T_D0 Z σ (m1_X_mem Z i), m1_S_map]
theorem m1_J'_mem (σ : Z.Y.Γ) : entriesInSubring (levelJFunctions Z) (regularRepresentationMatrix Z (W.J' σ) (basisBracketSeries Z)) :=
  m1_U_mem Z (fun i j => (W.J_mem σ i j).2) (m1_X_mem Z)
theorem m1_S_J' (σ : Z.Y.Γ) : blockCombinationMatrix Z.M.R (basisBracketSeries Z) * regularRepresentationMatrix Z (W.J' σ) (basisBracketSeries Z) = W.J' σ * blockCombinationMatrix Z.M.R (basisBracketSeries Z) :=
  m1_S_U Z (fun i j => (W.J_mem σ i j).2) (m1_X_mem Z)
theorem galoisTwistSeries_map_eq_mul_blockCombination (σ : Z.Y.Γ) : (blockCombinationMatrix Z.M.R (basisBracketSeries Z)).map (galoisTwistSeries Z σ) * (regularRepresentationMatrix Z W.e (basisBracketSeries Z)).map (galoisTwistSeries Z σ) =
    W.e.map (galoisTwistSeries Z σ) * (blockCombinationMatrix Z.M.R (basisBracketSeries Z)).map (galoisTwistSeries Z σ) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, m1_S_E]

theorem m1_map_smul {κ κ' : Type} (φ : PS m Z.G.CC →+* PS m Z.G.CC) (c : PS m Z.G.CC)
    (M : Matrix κ κ' (PS m Z.G.CC)) : (c • M).map φ = φ c • M.map φ :=
  Matrix.ext fun i j => by simp

def directImageModule : Z.M1 where
  N := W.N + 1
  e := Z.q • regularRepresentationMatrix Z W.e (basisBracketSeries Z)
  A := Z.q • regularRepresentationMatrix Z W.A (basisBracketSeries Z) + Matrix.diagonal fun I =>
    Z.q ^ W.N * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1) * eulerLogDerivBasis Z (finProdFinEquiv.symm I).2
  e_mem := m1_In_smul (m1_q_mem Z) (m1_E_mem Z W)
  A_mem i j := by
    refine (levelJFunctions Z).add_mem (m1_In_smul (m1_q_mem Z) (m1_A_mem Z W) i j) ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact (levelJFunctions Z).mul_mem ((levelJFunctions Z).mul_mem ((levelJFunctions Z).pow_mem (m1_q_mem Z) _) (m1_q0_mem Z)) (m1_L_mem Z _)
    · exact (levelJFunctions Z).zero_mem
  e_idem := by
    have : regularRepresentationMatrix Z W.e (basisBracketSeries Z) * regularRepresentationMatrix Z W.e (basisBracketSeries Z) = Z.q ^ W.N • regularRepresentationMatrix Z W.e (basisBracketSeries Z) :=
      m1_S_inj Z (m1_In_mul (m1_E_mem Z W) (m1_E_mem Z W))
        (m1_In_smul ((levelJFunctions Z).pow_mem (m1_q_mem Z) _) (m1_E_mem Z W)) (by
          rw [← Matrix.mul_assoc, m1_S_E, Matrix.mul_assoc, m1_S_E, ← Matrix.mul_assoc, W.e_idem, Matrix.mul_smul,
            m1_S_E, Matrix.smul_mul])
    rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  e_tr := by
    rw [Matrix.trace_smul, m1_U_trace Z W.e_mem (by
      rw [W.e_tr]; exact (levelJFunctions Z).mul_mem (natCast_mem _ _) ((levelJFunctions Z).pow_mem (m1_q_mem Z) _)), W.e_tr, smul_eq_mul]
    push_cast; ring
  J σ := Z.q • regularRepresentationMatrix Z (W.J σ) fun i => galoisTwistSeries Z σ (basisBracketSeries Z i)
  J' σ := galoisTwistSeries Z σ Z.q • ((galoisBasisComponentMatrix Z Z.M.R σ⁻¹).map (galoisTwistSeries Z σ) * regularRepresentationMatrix Z (W.J' σ) (basisBracketSeries Z))
  J_mem σ i j := ⟨m1_In_smul (m1_q_mem Z) (m1_J_mem Z W σ) i j, m1_In_smul (m1_T_D1 Z σ (m1_q_mem Z))
    (m1_In_mul (m1_In_T Z σ (m1_P_mem Z _ _)) (m1_J'_mem Z W σ)) i j⟩
  J_e σ := by
    have h := W.J_e σ
    rw [m1_T_eq] at h ⊢
    have : regularRepresentationMatrix Z W.e (basisBracketSeries Z) * (regularRepresentationMatrix Z (W.J σ) fun i => galoisTwistSeries Z σ (basisBracketSeries Z i)) * (regularRepresentationMatrix Z W.e (basisBracketSeries Z)).map (galoisTwistSeries Z σ) =
        Z.q ^ W.N • ((regularRepresentationMatrix Z (W.J σ) fun i => galoisTwistSeries Z σ (basisBracketSeries Z i)) * (regularRepresentationMatrix Z W.e (basisBracketSeries Z)).map (galoisTwistSeries Z σ)) :=
      m1_S_inj Z (m1_In_mul (m1_In_mul (m1_E_mem Z W) (m1_J_mem Z W σ)) (m1_In_T Z σ (m1_E_mem Z W)))
        (m1_In_smul ((levelJFunctions Z).pow_mem (m1_q_mem Z) _) (m1_In_mul (m1_J_mem Z W σ) (m1_In_T Z σ (m1_E_mem Z W)))) (by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, m1_S_E, m1_S_J,
            Matrix.mul_assoc W.e, m1_S_J, ← Matrix.mul_assoc, Matrix.mul_assoc (W.e * W.J σ), Matrix.mul_assoc (W.J σ),
            galoisTwistSeries_map_eq_mul_blockCombination, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul])
    simp only [m1_map_smul, Matrix.smul_mul, Matrix.mul_smul, this, smul_smul]
    congr 1; ring
  J_inv σ := by
    obtain ⟨M, h⟩ := W.J_inv σ
    rw [m1_T_eq] at h ⊢
    have : (galoisBasisComponentMatrix Z Z.M.R σ⁻¹).map (galoisTwistSeries Z σ) * regularRepresentationMatrix Z (W.J' σ) (basisBracketSeries Z) * (regularRepresentationMatrix Z (W.J σ) fun i => galoisTwistSeries Z σ (basisBracketSeries Z i)) *
        (regularRepresentationMatrix Z W.e (basisBracketSeries Z)).map (galoisTwistSeries Z σ) = (Z.q * galoisTwistSeries Z σ Z.q) ^ M • (regularRepresentationMatrix Z W.e (basisBracketSeries Z)).map (galoisTwistSeries Z σ) :=
      m1_ST_inj Z σ (m1_In_mul (m1_In_mul (m1_In_mul (m1_In_T Z σ (m1_P_mem Z _ _)) (m1_J'_mem Z W σ))
        (m1_J_mem Z W σ)) (m1_In_T Z σ (m1_E_mem Z W)))
        (m1_In_smul ((levelJFunctions Z).pow_mem ((levelJFunctions Z).mul_mem (m1_q_mem Z) (m1_T_D1 Z σ (m1_q_mem Z))) _)
          (m1_In_T Z σ (m1_E_mem Z W))) (by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, m1_S_P', m1_S_J',
            Matrix.mul_assoc (W.J' σ), m1_S_J, ← Matrix.mul_assoc, Matrix.mul_assoc (W.J' σ * W.J σ),
            galoisTwistSeries_map_eq_mul_blockCombination, ← Matrix.mul_assoc, h, Matrix.smul_mul])
    refine ⟨M + 1, ?_⟩
    simp only [m1_map_smul, Matrix.smul_mul, Matrix.mul_smul, this, smul_smul]
    congr 1; ring

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
