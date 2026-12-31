import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.GeneratorMatrix

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable {I : Type} {n : ℕ}

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem isFixedBySubgroup_gammaProductDefect (H1 : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (hγ : γ ∈ H1)
    (e : Fin (n + 1) → Cb) (V : I → I → Cb)
    (he : ∀ i, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (e i))
    (hV : ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tiltEntrywiseSmul p τ V = V) (i : Fin (n + 1)) (j j' : I) :
    isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (gammaProductDefect γ e V i j j') := by
  intro τ hτ
  have hτ' := conj_mem_inf_cyclotomicCharKer H1 γ τ hγ hτ
  have hτγ : τ * γ = γ * (γ⁻¹ * τ * γ) := by group
  have hVτ : τ • V j' j = V j' j := congrFun (congrFun (hV τ hτ) j') j
  unfold gammaProductDefect
  rw [smul_sub, smul_mul', smul_smul, hτγ, mul_smul, he i _ hτ', hVτ]
  congr 1
  split_ifs
  · exact he i τ hτ
  · exact smul_zero τ

theorem gammaProductMatrix_spec (TD : CyclotomicTiltData p Cb) (H1 : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p)
    (hγ : γ ∈ H1) (e : Fin (n + 1) → Cb) (V : I → I → Cb) (ep : ℝ)
    (crd : Cb → Fin (n + 1) → Cb)
    (hcE : ∀ x, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x → ∀ i, crd x i ∈ (tiltKerChiFixed p : Set Cb))
    (hcS : ∀ x, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x → x = ∑ i, crd x i * e i)
    (hcB : ∀ x, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x → ∀ i, ‖crd x i‖ ≤ (p : ℝ) ^ ep * ‖x‖)
    (he : ∀ i, ‖e i‖ ≤ 1 ∧ isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (e i))
    (hγe : ∀ i, ‖γ • e i - e i‖ ≤ (p : ℝ) ^ (-(3 : ℤ)))
    (hVm : isNullColMatrix V) (hV3 : matrixSupNorm (V - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)))
    (hVf : ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tiltEntrywiseSmul p τ V = V) :
    (∀ r c, gammaProductMatrix crd γ e V r c ∈ (tiltKerChiFixed p : Set Cb)) ∧
    isNullColMatrix (gammaProductMatrix crd γ e V) ∧
    matrixSupNorm (gammaProductMatrix crd γ e V - infiniteIdentityMatrix) ≤ (p : ℝ) ^ ep * (p : ℝ) ^ (-(3 : ℤ)) ∧
    ∀ i j j', ∑ i', e i' * gammaProductMatrix crd γ e V (i', j') (i, j) = γ • e i * V j' j := by
  have hfixD := isFixedBySubgroup_gammaProductDefect H1 γ hγ e V (fun i => (he i).2) hVf
  have hpe : 0 ≤ (p : ℝ) ^ ep := by positivity
  have hDle := gammaProductDefect_le TD γ e V hVm (fun i => (he i).1) hγe hV3
  have hsub := gammaProductMatrix_sub crd γ e V
  have hAle : ∀ r c, ‖(gammaProductMatrix crd γ e V -
      (infiniteIdentityMatrix : Fin (n + 1) × I → Fin (n + 1) × I → Cb)) r c‖ ≤
      (p : ℝ) ^ ep * (p : ℝ) ^ (-(3 : ℤ)) := fun r c => by
    rw [hsub]
    exact (hcB _ (hfixD _ _ _) _).trans (mul_le_mul_of_nonneg_left (hDle _ _ _).1 hpe)
  have hAm' : isNullColMatrix (gammaProductMatrix crd γ e V -
      (infiniteIdentityMatrix : Fin (n + 1) × I → Fin (n + 1) × I → Cb)) := by
    refine isMat_mk _ hAle fun c => ?_
    have hVm1 : isNullColMatrix (V - (infiniteIdentityMatrix : I → I → Cb)) := by
      rw [sub_eq_add_neg]; exact isMat_add hVm (isMat_neg isMat_one)
    have t1 : Tendsto (fun r : Fin (n + 1) × I => ‖V r.2 c.2‖) cofinite (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 ((isNullColMatrix_tendsto_column hVm c.2).comp tendsto_snd_fin_prod_cofinite)
    have t2 : Tendsto (fun r : Fin (n + 1) × I => ‖(V - (infiniteIdentityMatrix : I → I → Cb)) r.2 c.2‖)
        cofinite (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 ((isNullColMatrix_tendsto_column hVm1 c.2).comp tendsto_snd_fin_prod_cofinite)
    have t3 := (t1.max t2).const_mul ((p : ℝ) ^ ep)
    rw [max_self, mul_zero] at t3
    refine squeeze_zero_norm (fun r => ?_) t3
    rw [hsub]
    exact (hcB _ (hfixD _ _ _) _).trans (mul_le_mul_of_nonneg_left (hDle _ _ _).2 hpe)
  refine ⟨fun r c => ?_, ?_, matrixSupNorm_le_of_forall_le (by positivity) hAle, fun i j j' =>
    gammaProductMatrix_sum crd γ e V i j j' (hcS _ (hfixD _ _ _))⟩
  · intro σ hσ
    simp only [gammaProductMatrix]
    rw [smul_add, hcE _ (hfixD _ _ _) _ σ hσ]
    congr 1
    unfold infiniteIdentityMatrix; split_ifs
    · exact smul_one σ
    · exact smul_zero σ
  · have : gammaProductMatrix crd γ e V = (gammaProductMatrix crd γ e V -
        (infiniteIdentityMatrix : Fin (n + 1) × I → Fin (n + 1) × I → Cb)) + infiniteIdentityMatrix := by abel
    rw [this]; exact isMat_add hAm' isMat_one

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
