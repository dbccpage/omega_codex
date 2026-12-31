import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.LevelSubgroup

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def frameCombinationAddHom {I J : Type} (g : J → I → ℂ_[p]) (hg1 : ∀ j i, ‖g j i‖ ≤ 1) (j : J) (i : I) :
    nullColMatrix ℂ_[p] J →+ ℂ_[p] where
  toFun M := ∑' j', M.1 j' j * g j' i
  map_zero' := by simp
  map_add' M N := by
    rw [← (summable_mul_of_tendsto_zero_of_bounded (isNullColMatrix_tendsto_column M.2 j) (fun j' => hg1 j' i)).tsum_add
      (summable_mul_of_tendsto_zero_of_bounded (isNullColMatrix_tendsto_column N.2 j) (fun j' => hg1 j' i))]
    refine tsum_congr (fun j' => ?_)
    rw [nullColMatrix_val_add, Pi.add_apply, Pi.add_apply, add_mul]

theorem frameCombinationAddHom_apply {I J : Type} (g : J → I → ℂ_[p]) (hg1 : ∀ j i, ‖g j i‖ ≤ 1) (j : J)
    (i : I) (M : nullColMatrix ℂ_[p] J) : frameCombinationAddHom g hg1 j i M = ∑' j', M.1 j' j * g j' i := rfl

theorem frameCombinationAddHom_le {I J : Type} [Nonempty J] (g : J → I → ℂ_[p]) (hg1 : ∀ j i, ‖g j i‖ ≤ 1)
    (j : J) (i : I) (M : nullColMatrix ℂ_[p] J) : ‖frameCombinationAddHom g hg1 j i M‖ ≤ ‖M‖ := by
  rw [frameCombinationAddHom_apply]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun j' => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg1 j' i)).trans (nullColMatrix_norm_entry_le M j' j)

theorem frameCombinationAddHom_cont {I J : Type} [Nonempty J] (g : J → I → ℂ_[p]) (hg1 : ∀ j i, ‖g j i‖ ≤ 1)
    (j : J) (i : I) : Continuous (frameCombinationAddHom g hg1 j i) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun M => by
    rw [one_mul]; exact frameCombinationAddHom_le g hg1 j i M)

theorem rho_contOn {I : Type} [Nonempty I] {H : Subgroup (baseGaloisGroup p)}
    {V : baseGaloisGroup p → I → I → ℂ_[p]} (hV : isIntegralContinuousCocycle p H V) {v : I → ℂ_[p]}
    (hv1 : ∀ i, ‖v i‖ ≤ 1) (hvc : Tendsto v cofinite (𝓝 0)) (i : I) :
    ContinuousOn (fun σ => semilinearMatrixAction p V σ v i) (H : Set (baseGaloisGroup p)) := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  intro σ0 hσ0
  show Tendsto _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := cocycleRingElem_cont hV hσ0 (half_pos hε)
  have h2 := (eventually_forall_norm_smul_sub_smul_lt v hvc σ0 (half_pos hε)).filter_mono
    (nhdsWithin_le_nhds (s := (H : Set (baseGaloisGroup p))))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with σ hU hC hσ
  let C : nullColMatrix ℂ_[p] I := ⟨equalColumnsMatrix₂ v, isMat_col hvc⟩
  have hval : ∀ ρ ∈ H, semilinearMatrixAction p V ρ v i = (cocycleRingElem H V hV ρ * czeroMatrixGaloisHom ρ C).1 i i0 := by
    intro ρ hρ
    rw [nullColMatrix_val_mul, cocycleRingElem_val hV hρ]
    rfl
  rw [dist_eq_norm, hval σ hσ, hval σ0 hσ0]
  have hsub : (cocycleRingElem H V hV σ * czeroMatrixGaloisHom σ C).1 i i0 - (cocycleRingElem H V hV σ0 * czeroMatrixGaloisHom σ0 C).1 i i0
      = (cocycleRingElem H V hV σ * czeroMatrixGaloisHom σ C - cocycleRingElem H V hV σ0 * czeroMatrixGaloisHom σ0 C).1 i i0 := by
    rw [nullColMatrix_val_sub]; rfl
  rw [hsub]
  refine lt_of_le_of_lt (nullColMatrix_norm_entry_le _ i i0) ?_
  have e : cocycleRingElem H V hV σ * czeroMatrixGaloisHom σ C - cocycleRingElem H V hV σ0 * czeroMatrixGaloisHom σ0 C =
      (cocycleRingElem H V hV σ - cocycleRingElem H V hV σ0) * czeroMatrixGaloisHom σ C +
        cocycleRingElem H V hV σ0 * (czeroMatrixGaloisHom σ C - czeroMatrixGaloisHom σ0 C) := by noncomm_ring
  rw [e]
  have hCn : ‖czeroMatrixGaloisHom σ C‖ ≤ 1 := by
    rw [czeroMatrixGaloisHom_norm]
    exact nullColMatrix_norm_le_of_forall_le _ _ zero_le_one (fun k _ => hv1 k)
  have hdiff : ‖czeroMatrixGaloisHom σ C - czeroMatrixGaloisHom σ0 C‖ ≤ ε / 2 := by
    refine nullColMatrix_norm_le_of_forall_le _ _ (half_pos hε).le (fun k j => ?_)
    rw [nullColMatrix_val_sub, Pi.sub_apply, Pi.sub_apply, czeroMatrixGaloisHom_val, czeroMatrixGaloisHom_val]
    exact (hC k).le
  calc ‖(cocycleRingElem H V hV σ - cocycleRingElem H V hV σ0) * czeroMatrixGaloisHom σ C +
        cocycleRingElem H V hV σ0 * (czeroMatrixGaloisHom σ C - czeroMatrixGaloisHom σ0 C)‖
      ≤ max ‖(cocycleRingElem H V hV σ - cocycleRingElem H V hV σ0) * czeroMatrixGaloisHom σ C‖
          ‖cocycleRingElem H V hV σ0 * (czeroMatrixGaloisHom σ C - czeroMatrixGaloisHom σ0 C)‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max (ε / 2) (ε / 2) := by
        refine max_le_max ?_ ?_
        · refine (norm_mul_le _ _).trans ?_
          calc _ ≤ ‖cocycleRingElem H V hV σ - cocycleRingElem H V hV σ0‖ * 1 :=
                mul_le_mul_of_nonneg_left hCn (norm_nonneg _)
            _ ≤ ε / 2 := by rw [mul_one]; exact hU.le
        · refine (norm_mul_le _ _).trans ?_
          calc _ ≤ 1 * (ε / 2) :=
                mul_le_mul (cocycleRingElem_norm_le hV σ0) hdiff (norm_nonneg _) zero_le_one
            _ = ε / 2 := one_mul _
    _ < ε := by rw [max_self]; exact half_lt_self hε

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
