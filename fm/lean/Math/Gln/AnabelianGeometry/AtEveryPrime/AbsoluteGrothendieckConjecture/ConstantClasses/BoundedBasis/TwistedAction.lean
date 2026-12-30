import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldAction

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section

section M
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PBAtEveryPrime p h} {n : ℕ} (hG : spectralNormMultiplicativeAtEveryPrime D n) {m : ℕ}

theorem toLevelFractionField_det_and_adjugate_atEveryPrime (M : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K)) (hM : ∀ i k, D.A n D.F (M i k)) :
    toLevelFractionFieldAtEveryPrime hG M.det = (M.map (toLevelFractionFieldAtEveryPrime hG)).det ∧ ∀ i k, toLevelFractionFieldAtEveryPrime hG (M.adjugate i k) = (M.map (toLevelFractionFieldAtEveryPrime hG)).adjugate i k := by
  obtain ⟨M', h1, h2, h3⟩ := exists_subring_matrix_det_adjugate (bkSAtEveryPrime D n) M (fun i k => (mem_levelSubring_iff_atEveryPrime D n).2 (hM i k))
  have hj : ∀ x : bkSAtEveryPrime D n, toLevelFractionFieldAtEveryPrime hG x = bkιAtEveryPrime hG x := fun x => toLevelFractionField_eq_atEveryPrime hG ((mem_levelSubring_iff_atEveryPrime D n).1 x.2)
  have e : (bkιAtEveryPrime hG).mapMatrix M' = M.map (toLevelFractionFieldAtEveryPrime hG) := by
    ext i k
    rw [RingHom.mapMatrix_apply, map_apply, map_apply, ← h1, hj]
  refine ⟨?_, fun i k => ?_⟩
  · rw [← h2, hj, RingHom.map_det, e]
  · rw [← h3, hj, ← e, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, map_apply]

theorem matrix_map_mul_toLevelFractionField_atEveryPrime (M M' : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K)) (hM : ∀ i k, D.A n D.F (M i k))
    (hM' : ∀ i k, D.A n D.F (M' i k)) : (M * M').map (toLevelFractionFieldAtEveryPrime hG) = M.map (toLevelFractionFieldAtEveryPrime hG) * M'.map (toLevelFractionFieldAtEveryPrime hG) := by
  ext i k
  rw [map_apply, mul_apply, mul_apply, toLevelFractionField_sum_atEveryPrime hG _ _ fun l _ => levelRing_mul_atEveryPrime (hM i l) (hM' l k)]
  exact Finset.sum_congr rfl fun l _ => toLevelFractionField_mul_atEveryPrime hG (hM i l) (hM' l k)

theorem planeConst_mem_and_gaussNorm_eq_norm_atEveryPrime {c : D.K} (hc : c ∈ D.F) : D.IsConvergentOverSubfield n (kC c) ∧ D.ga n (kC c) = ‖c‖ := by
  refine ⟨⟨(twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) c).1, fun i j => ?_⟩, (twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) c).2⟩
  simp only [co, kC, RingHom.comp_apply, PowerSeries.coeff_C]
  split_ifs
  · rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hc, D.F.zero_mem]
  · rw [map_zero]
    exact D.F.zero_mem

end M
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : PlaneClassDataAtEveryPrime p h R} {n : ℕ} (hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n)

def fractionFieldTwistedActionAtEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : Fin R → bkΦAtEveryPrime hG := (D.U σ).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ fun r => bkσAtEveryPrime hG σ (v r)

theorem norm_fractionFieldTwistedAction_le_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : ‖fractionFieldTwistedActionAtEveryPrime hG σ v‖ ≤ ‖v‖ :=
  norm_mulVec_map_le_of_isometry _ _ (bkσ_norm_atEveryPrime hG σ) (fun r s => by
    rw [map_apply, norm_toLevelFractionField_atEveryPrime hG (D.U_A σ n r s).1]
    exact (D.levelSpectralNorm_le_levelNorm (levelRing_top_of_levelRing_atEveryPrime (D.U_A σ n r s).1)).trans (D.U_A σ n r s).2) v

theorem fractionFieldTwistedAction_inv_apply_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : fractionFieldTwistedActionAtEveryPrime hG σ⁻¹ (fractionFieldTwistedActionAtEveryPrime hG σ v) = v := by
  have e0 : ((D.U σ).map (toLevelFractionFieldAtEveryPrime hG)).map (bkσAtEveryPrime hG σ⁻¹) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionFieldAtEveryPrime hG) := by
    ext r s
    exact bkσ_j_atEveryPrime hG _ (D.U_A σ n r s).1
  have e1 : (fun r => bkσAtEveryPrime hG σ⁻¹ (fractionFieldTwistedActionAtEveryPrime hG σ v r)) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ v := by
    unfold fractionFieldTwistedActionAtEveryPrime
    rw [map_mulVec_eq_map_mulVec_map, e0]
    congr 1
    ext r
    exact bkσ_inv_atEveryPrime hG σ _
  have e2 : (1 : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)).map (toLevelFractionFieldAtEveryPrime hG) = 1 :=
    Matrix.map_one _ (toLevelFractionField_zero_atEveryPrime hG) (toFractionField_one_atEveryPrime hG)
  show (D.U σ⁻¹).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ (fun r => bkσAtEveryPrime hG σ⁻¹ (fractionFieldTwistedActionAtEveryPrime hG σ v r)) = v
  rw [e1, mulVec_mulVec, ← matrix_map_mul_toLevelFractionField_atEveryPrime hG (D.U σ⁻¹) ((D.U σ).map (D.a2 σ⁻¹)) (fun i k => (D.U_A _ n i k).1)
    (fun i k => levelRing_action_mem_atEveryPrime _ _ (D.U_A σ n i k).1), ← D.U_mul, inv_mul_cancel, D.U_one, e2, one_mulVec]

theorem norm_fractionFieldTwistedAction_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : ‖fractionFieldTwistedActionAtEveryPrime hG σ v‖ = ‖v‖ :=
  le_antisymm (norm_fractionFieldTwistedAction_le_atEveryPrime hG σ v) (by
    have := norm_fractionFieldTwistedAction_le_atEveryPrime hG σ⁻¹ (fractionFieldTwistedActionAtEveryPrime hG σ v)
    rwa [fractionFieldTwistedAction_inv_apply_atEveryPrime] at this)

theorem twistFactor_mem_levelRing_and_spectralNorm_eq_one_atEveryPrime (σ : D.Γ) : D.A n D.F (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) ∧
    D.sp n (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) = 1 := by
  have h1 := planeConst_mem_and_gaussNorm_eq_norm_atEveryPrime (D := D.toPBAtEveryPrime) (n := n) (c := (D.ck σ)⁻¹) (D.F.inv_mem (D.io_mem_field _))
  refine ⟨levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime h1.1) (D.bracket_mem_levelRing n _ _), ?_⟩
  rw [mul_comm, D.levelSpectralNorm_groupLike_mul _ (levelRing_top_of_levelRing_atEveryPrime (levelRing_of_convergent_atEveryPrime h1.1)), sp_eq_ga_of_T2_atEveryPrime h1.1.1, h1.2, norm_inv, D.norm_ck_eq_one, inv_one]

def bkbAtEveryPrime (σ : D.Γ) : (Fin R → bkΦAtEveryPrime hG) →+ (Fin R → bkΦAtEveryPrime hG) :=
  AddMonoidHom.mk' (fun v => toLevelFractionFieldAtEveryPrime hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • fractionFieldTwistedActionAtEveryPrime hG σ v) (fun v w => smul_mulVec_map_add _ _ _ v w)

theorem scaledTwistedAction_eq_smul_fractionFieldTwistedAction_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) :
    bkbAtEveryPrime hG σ v = toLevelFractionFieldAtEveryPrime hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • fractionFieldTwistedActionAtEveryPrime hG σ v := rfl

theorem scaledTwistedAction_smul_atEveryPrime (σ : D.Γ) (c : bkΦAtEveryPrime hG) (v : Fin R → bkΦAtEveryPrime hG) : bkbAtEveryPrime hG σ (c • v) = bkσAtEveryPrime hG σ c • bkbAtEveryPrime hG σ v :=
  smul_mulVec_map_smul _ _ _ c v

theorem norm_scaledTwistedAction_atEveryPrime (σ : D.Γ) (v : Fin R → bkΦAtEveryPrime hG) : ‖bkbAtEveryPrime hG σ v‖ = ‖v‖ := by
  rw [scaledTwistedAction_eq_smul_fractionFieldTwistedAction_atEveryPrime, norm_smul, norm_fractionFieldTwistedAction_atEveryPrime, norm_toLevelFractionField_atEveryPrime hG (twistFactor_mem_levelRing_and_spectralNorm_eq_one_atEveryPrime σ).1, (twistFactor_mem_levelRing_and_spectralNorm_eq_one_atEveryPrime σ).2, one_mul]

theorem fractionTwist_toFractionField_atEveryPrime (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) (hv : ∀ r, D.A n D.F (v r)) :
    bkbAtEveryPrime hG σ (fun r => toLevelFractionFieldAtEveryPrime hG (v r)) = fun r => toLevelFractionFieldAtEveryPrime hG (D.star σ v r) := by
  ext r
  have hA : ∀ s, D.A n D.F (D.U σ r s * D.a2 σ (v s)) := fun s => levelRing_mul_atEveryPrime (D.U_A σ n r s).1 (levelRing_action_mem_atEveryPrime σ _ (hv s))
  have e : D.star σ v r = (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) * ∑ s, D.U σ r s * D.a2 σ (v s) := rfl
  rw [e, toLevelFractionField_mul_atEveryPrime hG (twistFactor_mem_levelRing_and_spectralNorm_eq_one_atEveryPrime σ).1 (levelRing_sum_atEveryPrime _ _ fun s _ => hA s), toLevelFractionField_sum_atEveryPrime hG _ _ fun s _ => hA s, scaledTwistedAction_eq_smul_fractionFieldTwistedAction_atEveryPrime,
    Pi.smul_apply, smul_eq_mul]
  refine congrArg _ ?_
  show ∑ s, toLevelFractionFieldAtEveryPrime hG (D.U σ r s) * bkσAtEveryPrime hG σ (toLevelFractionFieldAtEveryPrime hG (v s)) = _
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toLevelFractionField_mul_atEveryPrime hG (D.U_A σ n r s).1 (levelRing_action_mem_atEveryPrime σ _ (hv s)), ← bkσ_j_atEveryPrime hG σ (hv s)]

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
