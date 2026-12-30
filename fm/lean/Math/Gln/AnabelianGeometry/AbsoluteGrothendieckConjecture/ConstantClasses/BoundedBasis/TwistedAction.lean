import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.GramMatrixInverse

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section G
variable {Φ : Type} [NormedField Φ] {R : ℕ} (U : Matrix (Fin R) (Fin R) Φ) (σ : Φ →+* Φ)

theorem norm_mulVec_map_le_of_isometry [IsUltrametricDist Φ] (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hU : ∀ r s, ‖U r s‖ ≤ 1) (v : Fin R → Φ) :
    ‖U *ᵥ fun r => σ (v r)‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => ?_
  show ‖∑ s, U r s * σ (v s)‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun s _ => ?_
  rw [norm_mul, hσ]
  calc _ ≤ 1 * ‖v‖ := mul_le_mul (hU r s) (norm_le_pi_norm v s) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem map_mulVec_eq_map_mulVec_map (w : Fin R → Φ) : (fun r => σ ((U *ᵥ w) r)) = U.map σ *ᵥ fun r => σ (w r) := by
  ext r
  simp [mulVec, dotProduct, map_sum]

theorem smul_mulVec_map_add (c : Φ) (v w : Fin R → Φ) : c • (U *ᵥ fun r => σ ((v + w) r)) =
    c • (U *ᵥ fun r => σ (v r)) + c • (U *ᵥ fun r => σ (w r)) := by
  rw [← smul_add, ← mulVec_add]
  congr 2
  ext r
  simp

theorem smul_mulVec_map_smul (c a : Φ) (v : Fin R → Φ) : c • (U *ᵥ fun r => σ ((a • v) r)) =
    σ a • c • (U *ᵥ fun r => σ (v r)) := by
  rw [smul_comm (σ a), ← mulVec_smul U (σ a)]
  congr 2
  ext r
  simp
end G

section M
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ} (hG : spectralNormMultiplicative D n) {m : ℕ}

theorem toLevelFractionField_det_and_adjugate (M : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K)) (hM : ∀ i k, D.A n D.F (M i k)) :
    toLevelFractionField hG M.det = (M.map (toLevelFractionField hG)).det ∧ ∀ i k, toLevelFractionField hG (M.adjugate i k) = (M.map (toLevelFractionField hG)).adjugate i k := by
  obtain ⟨M', h1, h2, h3⟩ := exists_subring_matrix_det_adjugate (bkS D n) M (fun i k => (mem_levelSubring_iff D n).2 (hM i k))
  have hj : ∀ x : bkS D n, toLevelFractionField hG x = bkι hG x := fun x => toLevelFractionField_eq hG ((mem_levelSubring_iff D n).1 x.2)
  have e : (bkι hG).mapMatrix M' = M.map (toLevelFractionField hG) := by
    ext i k
    rw [RingHom.mapMatrix_apply, map_apply, map_apply, ← h1, hj]
  refine ⟨?_, fun i k => ?_⟩
  · rw [← h2, hj, RingHom.map_det, e]
  · rw [← h3, hj, ← e, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, map_apply]

theorem matrix_map_mul_toLevelFractionField (M M' : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K)) (hM : ∀ i k, D.A n D.F (M i k))
    (hM' : ∀ i k, D.A n D.F (M' i k)) : (M * M').map (toLevelFractionField hG) = M.map (toLevelFractionField hG) * M'.map (toLevelFractionField hG) := by
  ext i k
  rw [map_apply, mul_apply, mul_apply, toLevelFractionField_sum hG _ _ fun l _ => levelRing_mul (hM i l) (hM' l k)]
  exact Finset.sum_congr rfl fun l _ => toLevelFractionField_mul hG (hM i l) (hM' l k)

theorem planeConst_mem_and_gaussNorm_eq_norm {c : D.K} (hc : c ∈ D.F) : D.IsConvergentOverSubfield n (kC c) ∧ D.ga n (kC c) = ‖c‖ := by
  refine ⟨⟨(twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) c).1, fun i j => ?_⟩, (twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) c).2⟩
  simp only [co, kC, RingHom.comp_apply, PowerSeries.coeff_C]
  split_ifs
  · rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hc, D.F.zero_mem]
  · rw [map_zero]
    exact D.F.zero_mem
end M

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : PlaneClassData p h R} {n : ℕ} (hG : spectralNormMultiplicative D.toPB n)

def fractionFieldTwistedAction (σ : D.Γ) (v : Fin R → bkΦ hG) : Fin R → bkΦ hG := (D.U σ).map (toLevelFractionField hG) *ᵥ fun r => bkσ hG σ (v r)

theorem norm_fractionFieldTwistedAction_le (σ : D.Γ) (v : Fin R → bkΦ hG) : ‖fractionFieldTwistedAction hG σ v‖ ≤ ‖v‖ :=
  norm_mulVec_map_le_of_isometry _ _ (bkσ_norm hG σ) (fun r s => by
    rw [map_apply, norm_toLevelFractionField hG (D.U_A σ n r s).1]
    exact (D.levelSpectralNorm_le_levelNorm (levelRing_top_of_levelRing (D.U_A σ n r s).1)).trans (D.U_A σ n r s).2) v

theorem fractionFieldTwistedAction_inv_apply (σ : D.Γ) (v : Fin R → bkΦ hG) : fractionFieldTwistedAction hG σ⁻¹ (fractionFieldTwistedAction hG σ v) = v := by
  have e0 : ((D.U σ).map (toLevelFractionField hG)).map (bkσ hG σ⁻¹) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionField hG) := by
    ext r s
    exact bkσ_j hG _ (D.U_A σ n r s).1
  have e1 : (fun r => bkσ hG σ⁻¹ (fractionFieldTwistedAction hG σ v r)) = ((D.U σ).map (D.a2 σ⁻¹)).map (toLevelFractionField hG) *ᵥ v := by
    unfold fractionFieldTwistedAction
    rw [map_mulVec_eq_map_mulVec_map, e0]
    congr 1
    ext r
    exact bkσ_inv hG σ _
  have e2 : (1 : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)).map (toLevelFractionField hG) = 1 :=
    Matrix.map_one _ (toLevelFractionField_zero hG) (toFractionField_one hG)
  show (D.U σ⁻¹).map (toLevelFractionField hG) *ᵥ (fun r => bkσ hG σ⁻¹ (fractionFieldTwistedAction hG σ v r)) = v
  rw [e1, mulVec_mulVec, ← matrix_map_mul_toLevelFractionField hG (D.U σ⁻¹) ((D.U σ).map (D.a2 σ⁻¹)) (fun i k => (D.U_A _ n i k).1)
    (fun i k => levelRing_action_mem _ _ (D.U_A σ n i k).1), ← D.U_mul, inv_mul_cancel, D.U_one, e2, one_mulVec]

theorem norm_fractionFieldTwistedAction (σ : D.Γ) (v : Fin R → bkΦ hG) : ‖fractionFieldTwistedAction hG σ v‖ = ‖v‖ :=
  le_antisymm (norm_fractionFieldTwistedAction_le hG σ v) (by
    have := norm_fractionFieldTwistedAction_le hG σ⁻¹ (fractionFieldTwistedAction hG σ v)
    rwa [fractionFieldTwistedAction_inv_apply] at this)

theorem twistFactor_mem_levelRing_and_spectralNorm_eq_one (σ : D.Γ) : D.A n D.F (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) ∧
    D.sp n (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) = 1 := by
  have h1 := planeConst_mem_and_gaussNorm_eq_norm (D := D.toPB) (n := n) (c := (D.ck σ)⁻¹) (D.F.inv_mem (D.io_mem_field _))
  refine ⟨levelRing_mul (levelRing_of_convergent h1.1) (D.bracket_mem_levelRing n _ _), ?_⟩
  rw [mul_comm, D.levelSpectralNorm_groupLike_mul _ (levelRing_top_of_levelRing (levelRing_of_convergent h1.1)), sp_eq_ga_of_T2 h1.1.1, h1.2, norm_inv, D.norm_ck_eq_one, inv_one]

def bkb (σ : D.Γ) : (Fin R → bkΦ hG) →+ (Fin R → bkΦ hG) :=
  AddMonoidHom.mk' (fun v => toLevelFractionField hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • fractionFieldTwistedAction hG σ v) (fun v w => smul_mulVec_map_add _ _ _ v w)

theorem scaledTwistedAction_eq_smul_fractionFieldTwistedAction (σ : D.Γ) (v : Fin R → bkΦ hG) :
    bkb hG σ v = toLevelFractionField hG (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) • fractionFieldTwistedAction hG σ v := rfl

theorem scaledTwistedAction_smul (σ : D.Γ) (c : bkΦ hG) (v : Fin R → bkΦ hG) : bkb hG σ (c • v) = bkσ hG σ c • bkb hG σ v :=
  smul_mulVec_map_smul _ _ _ c v

theorem norm_scaledTwistedAction (σ : D.Γ) (v : Fin R → bkΦ hG) : ‖bkb hG σ v‖ = ‖v‖ := by
  rw [scaledTwistedAction_eq_smul_fractionFieldTwistedAction, norm_smul, norm_fractionFieldTwistedAction, norm_toLevelFractionField hG (twistFactor_mem_levelRing_and_spectralNorm_eq_one σ).1, (twistFactor_mem_levelRing_and_spectralNorm_eq_one σ).2, one_mul]

theorem fractionTwist_toFractionField (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) (hv : ∀ r, D.A n D.F (v r)) :
    bkb hG σ (fun r => toLevelFractionField hG (v r)) = fun r => toLevelFractionField hG (D.star σ v r) := by
  ext r
  have hA : ∀ s, D.A n D.F (D.U σ r s * D.a2 σ (v s)) := fun s => levelRing_mul (D.U_A σ n r s).1 (levelRing_action_mem σ _ (hv s))
  have e : D.star σ v r = (kC (D.ck σ)⁻¹ * D.br (-D.κ σ)) * ∑ s, D.U σ r s * D.a2 σ (v s) := rfl
  rw [e, toLevelFractionField_mul hG (twistFactor_mem_levelRing_and_spectralNorm_eq_one σ).1 (levelRing_sum _ _ fun s _ => hA s), toLevelFractionField_sum hG _ _ fun s _ => hA s, scaledTwistedAction_eq_smul_fractionFieldTwistedAction,
    Pi.smul_apply, smul_eq_mul]
  refine congrArg _ ?_
  show ∑ s, toLevelFractionField hG (D.U σ r s) * bkσ hG σ (toLevelFractionField hG (v s)) = _
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toLevelFractionField_mul hG (D.U_A σ n r s).1 (levelRing_action_mem σ _ (hv s)), ← bkσ_j hG σ (hv s)]

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
