import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.ProductConnection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.NormConditions

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

def levelFunctionRingAtEveryPrime : Subring (PS m Z.G.CC) :=
  genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (leaf_beta_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _)

def levelFunctionRingImageAtEveryPrime : Subring (PS m Z.G.CC) := (levelFunctionRingAtEveryPrime Z).comap ((tpΦAtEveryPrime Z).symm : PS m Z.G.CC →+* PS m Z.G.CC)

theorem coordChange_mem_levelFunctionRingImage_iff_atEveryPrime (f : PS m Z.G.CC) : tpΦAtEveryPrime Z f ∈ levelFunctionRingImageAtEveryPrime Z ↔ f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) := by
  rw [levelFunctionRingImageAtEveryPrime, Subring.mem_comap, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

def tpτAtEveryPrime (σ : Z.Y.Γ) : PS m Z.G.CC ≃+* PS m Z.G.CC := ((tpΦAtEveryPrime Z).symm.trans (galoisOnSeries Z.Y Z.B.wt σ)).trans (tpΦAtEveryPrime Z)

def fractionActionNewCoordsAtEveryPrime (σ : Z.Y.Γ) : LeafSeriesFractionField m Z.G.CC ≃+* LeafSeriesFractionField m Z.G.CC := ((fractionFieldAut (tpΦAtEveryPrime Z)).symm.trans (Z.τK σ)).trans (fractionFieldAut (tpΦAtEveryPrime Z))

theorem tau_coordChange_eq_coordChange_act_atEveryPrime (σ : Z.Y.Γ) (f : PS m Z.G.CC) : tpτAtEveryPrime Z σ (tpΦAtEveryPrime Z f) = tpΦAtEveryPrime Z (Z.Y.act Z.B.wt σ f) := by
  simp only [tpτAtEveryPrime, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, galoisOnSeries_apply]

theorem tauK_fractionFieldAut_atEveryPrime (σ : Z.Y.Γ) (x : LeafSeriesFractionField m Z.G.CC) : fractionActionNewCoordsAtEveryPrime Z σ (fractionFieldAut (tpΦAtEveryPrime Z) x) = fractionFieldAut (tpΦAtEveryPrime Z) (Z.τK σ x) := by
  simp only [fractionActionNewCoordsAtEveryPrime, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

theorem τK_E_atEveryPrime (σ : Z.Y.Γ) (x : LeafSeriesFractionField m Z.G.CC) : Z.τK σ ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt x) =
    ik (C (Z.v σ)) * ((sK m Z.G.CC)⁻¹ * EulerDerivationFractionField Z.B.wt (Z.τK σ x)) := by
  have h := fractionEuler_comm_of_extends_twist Z.B.wt _ _ (Z.τK σ : LeafSeriesFractionField m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) (Z.fieldAction_embedding σ) x
  simp only [RingHom.coe_coe] at h
  have e : (ik (C (Z.v σ)) : LeafSeriesFractionField m Z.G.CC) = (ik (C (Z.Y.ch σ (Z.B.wt 0))))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, LeafData₂AtEveryPrime.v]
    have : Z.Y.ch σ (-1) * Z.Y.ch σ (Z.B.wt 0) = 1 := by
      have h1 := ch_ne_zero₂ Z.Y σ 1
      simp only [Gal.ch, LatticeWithFormBasis.wt, Fin.cons_zero, zpow_neg, zpow_one] at h1 ⊢
      exact inv_mul_cancel₀ h1
    rw [this, map_one, map_one]
  rw [map_mul, map_inv₀, h, fractionCoord_eq_X_zero, Z.fieldAction_embedding, Gal.act, seriesTwist_X, map_mul, e, mul_inv, mul_assoc]

theorem map_tau_mapMatrix_coordChange_atEveryPrime (σ : Z.Y.Γ) {k : ℕ} (M : Matrix (Fin k) (Fin k) (PS m Z.G.CC)) :
    ((tpΦAtEveryPrime Z).mapMatrix M).map (tpτAtEveryPrime Z σ) = (tpΦAtEveryPrime Z).mapMatrix (M.map (Z.Y.act Z.B.wt σ)) := by
  ext i j : 1
  exact tau_coordChange_eq_coordChange_act_atEveryPrime Z σ _

theorem mapMatrix_coordChange_smul_atEveryPrime {k : ℕ} (c : PS m Z.G.CC) (M : Matrix (Fin k) (Fin k) (PS m Z.G.CC)) :
    (tpΦAtEveryPrime Z).mapMatrix (c • M) = tpΦAtEveryPrime Z c • (tpΦAtEveryPrime Z).mapMatrix M := by
  ext i j : 1
  exact map_mul (tpΦAtEveryPrime Z) c (M i j)

def productGroupConnectionAtEveryPrime (hN : CoordinateNormProperties p) (W : Z.M1) (μ0 : ℝ) (hS : Z.Small μ0) :
    Con p Z.G.CC μ0 m (Z.M.R * Z.Nx) (Z.M.n * Z.Nx) where
  toGrp := tpGAtEveryPrime Z
  P_iso := norm_succ_P_eq_norm_atEveryPrime Z hN
  hh := eulerCoeffNewCoordsAtEveryPrime Z
  auxSeriesZero i := by simp [eulerCoeffNewCoordsAtEveryPrime, Z.Q1.l_zero i]
  auxSeriesLe n a _ i := Le1_rad_eulerCoeffNewCoords_atEveryPrime Z hN hS n a i
  coeff_boundedOnClosedDisc i ρ h0 h1 := by
    obtain ⟨K, hK⟩ := Z.Q1.l_conv i ρ h0 h1
    exact ⟨_, Le1_eulerCoeffNewCoords_of_Le1_atEveryPrime Z h0.le h1 i hK⟩
  h0 := Z.Q1.dd 0
  coeff_zero_eq₂ := by
    simp only [eulerCoeffNewCoordsAtEveryPrime, LatticeWithFormBasis.wt, Fin.cons_zero, Int.cast_one, map_one, one_mul]
    rfl
  h0_conv ρ h0 h1 := ⟨_, boundedOnClosedDisc_of_coeff_le h0.le h1 (Z.Q1.invDerivLe 0)⟩
  D := eulerDerivationNewCoords (tpΦAtEveryPrime Z) (coordChange_C_atEveryPrime Z) Z.B.wt
  Derivation_embedding f := by
    obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
    have e : (ik (tpGAtEveryPrime Z).s : LeafSeriesFractionField m Z.G.CC) = fractionFieldAut (tpΦAtEveryPrime Z) (sK m Z.G.CC) := by
      rw [fractionCoord_eq_X_zero, fractionFieldAut_ik, coordChange_X_atEveryPrime]
      rfl
    rw [e, ← fractionFieldAut_ik, eulerDerivationNewCoords_fractionFieldAut, ← map_mul, mul_inv_cancel_left₀ sK_ne, fractionEuler_toFraction, fractionFieldAut_ik]
    exact congrArg ik (euler_sb_newCoords Z.Q1.l_zero Z.Q1.invDerivMul Z.B.wt f).symm
  Dg := levelFunctionRingImageAtEveryPrime Z
  Subring_converges f hf := by
    obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
    exact convergesOnOpenPolydisc_coordChange_atEveryPrime Z ((coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z f).1 hf)
  Const_mem_subring c := by
    rw [← coordChange_C_atEveryPrime, coordChange_mem_levelFunctionRingImage_iff_atEveryPrime]
    exact C_mem_genericCharacterSums (leaf_beta_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) c
  S_mem_subring := by
    have h := (coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z _).2 (X_mem_genericCharacterSums (leaf_beta_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) 0)
    rw [coordChange_X_atEveryPrime] at h
    exact h
  Derivation_mem_subring₃ f hf := by
    obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
    have h := (coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z _).2 (euler_mem_genericCharacterSums (leaf_beta_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) Z.B.wt
      ((coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z f).1 hf))
    rw [coordChange_eq_sb_atEveryPrime, ← euler_sb_newCoords Z.Q1.l_zero Z.Q1.invDerivMul] at h
    exact h
  q := tpΦAtEveryPrime Z Z.q
  q_mem := (coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z _).2 (q_mem_DD_powerDivisibleExponents_atEveryPrime Z)
  q_dom n a _ := nm_coordChange_q_sub_sp_top_lt_atEveryPrime Z hN n a
  N := W.N
  e := (tpΦAtEveryPrime Z).mapMatrix W.e
  A := (tpΦAtEveryPrime Z).mapMatrix W.A
  e_mem i j := (coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z _).2 (W.e_mem i j)
  A_mem i j := (coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z _).2 (W.A_mem i j)
  e_idem := by rw [← map_mul, W.e_idem, mapMatrix_coordChange_smul_atEveryPrime, map_pow]
  e_tr := by
    have h := congrArg (tpΦAtEveryPrime Z) W.e_tr
    rw [map_mul, map_pow, map_natCast] at h
    rw [← h, Matrix.trace, Matrix.trace, map_sum]
    rfl
  G := Z.Y.Γ
  Op H := ∃ U : Subgroup Z.Y.Γ, IsOpen (U : Set Z.Y.Γ) ∧ (U : Set Z.Y.Γ) ⊆ H
  Op_inter := by
    rintro H H' ⟨U, hU, h⟩ ⟨U', hU', h'⟩
    exact ⟨U ⊓ U', hU.inter hU', Set.inter_subset_inter h h'⟩
  ac := galoisOnConstants Z.Y
  ac_norm := Z.Y.isom
  v := Z.v
  v_near η hη := by
    obtain ⟨U, hU, h⟩ := exists_open_subgroup_norm_ch_mul_smul_sub_le Z.Y (-1) 1 η hη
    exact ⟨U, ⟨U, hU, subset_rfl⟩, fun σ hσ => by simpa [LeafData₂AtEveryPrime.v] using h σ hσ⟩
  ac_near x η hη := by
    obtain ⟨U, hU, h⟩ := exists_open_subgroup_norm_ch_mul_smul_sub_le Z.Y 1 x η hη
    refine ⟨U, ⟨U, hU, subset_rfl⟩, fun σ hσ => ?_⟩
    have e : galoisOnConstants Z.Y σ x / Z.v σ = Z.Y.ch σ 1 * σ • x := by
      simp only [LeafData₂AtEveryPrime.v, Gal.ch, zpow_neg, div_inv_eq_mul]
      exact mul_comm _ _
    rw [e]
    exact h σ hσ
  u σ i := Classical.choose (exists_subst_galois_eq_character_mul_atEveryPrime Z σ i)
  u_int σ i := (Classical.choose_spec (exists_subst_galois_eq_character_mul_atEveryPrime Z σ i)).1
  τ := tpτAtEveryPrime Z
  τ_eq σ f := by
    obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
    rw [tau_coordChange_eq_coordChange_act_atEveryPrime]
    exact coordSubst_twist (galoisOnConstants Z.Y σ : Z.G.CC →+* Z.G.CC) _ (fun i => (Classical.choose_spec (exists_subst_galois_eq_character_mul_atEveryPrime Z σ i)).1.1.1)
      Z.Q1.l_zero (fun i => (Classical.choose_spec (exists_subst_galois_eq_character_mul_atEveryPrime Z σ i)).2) f
  action_mem_subring_iff σ f := by
    obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
    rw [tau_coordChange_eq_coordChange_act_atEveryPrime, coordChange_mem_levelFunctionRingImage_iff_atEveryPrime, coordChange_mem_levelFunctionRingImage_iff_atEveryPrime]
    refine ⟨fun h => ?_, act_mem_DD_atEveryPrime Z σ⟩
    have h2 := act_mem_DD_atEveryPrime Z σ⁻¹ h
    rwa [galois_act_inv_act] at h2
  τK := fractionActionNewCoordsAtEveryPrime Z
  fieldAction_embedding σ f := by
    obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
    rw [← fractionFieldAut_ik, tauK_fractionFieldAut_atEveryPrime, Z.fieldAction_embedding, fractionFieldAut_ik, tau_coordChange_eq_coordChange_act_atEveryPrime]
  τK_D σ x := by
    obtain ⟨x, rfl⟩ := (fractionFieldAut (tpΦAtEveryPrime Z)).surjective x
    rw [eulerDerivationNewCoords_fractionFieldAut, tauK_fractionFieldAut_atEveryPrime, tauK_fractionFieldAut_atEveryPrime, eulerDerivationNewCoords_fractionFieldAut, τK_E_atEveryPrime, map_mul, fractionFieldAut_ik, coordChange_C_atEveryPrime]
  J σ := (tpΦAtEveryPrime Z).mapMatrix (W.J σ)
  J' σ := (tpΦAtEveryPrime Z).mapMatrix (W.J' σ)
  J_mem σ i j := ⟨(coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z _).2 (W.J_mem σ i j).1, (coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z _).2 (W.J_mem σ i j).2⟩
  J_e σ := by rw [map_tau_mapMatrix_coordChange_atEveryPrime, ← map_mul, ← map_mul, W.J_e, mapMatrix_coordChange_smul_atEveryPrime, map_pow, map_mul]
  J_inv σ := by
    obtain ⟨M, hM⟩ := W.J_inv σ
    exact ⟨M, by rw [map_tau_mapMatrix_coordChange_atEveryPrime, ← map_mul, ← map_mul, hM, mapMatrix_coordChange_smul_atEveryPrime, map_pow, map_mul, tau_coordChange_eq_coordChange_act_atEveryPrime]⟩

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
