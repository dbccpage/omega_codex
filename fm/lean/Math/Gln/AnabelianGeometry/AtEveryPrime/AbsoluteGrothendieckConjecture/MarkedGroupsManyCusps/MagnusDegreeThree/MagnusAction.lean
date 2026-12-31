import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.MagnusAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.InverseCuspGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis


namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  {e : Multiplicative ℤ_[p] →* V} {μ : V → List (Fin (g * 2 + m)) → ℤ_[p]}

theorem magnusCoordHandleWords_act_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) (hμ : IsMagnusSeries₂ p (bs α β x) μ) (σ : H0) (v : V) :
    magnusCoordHandleWords p μ (ρ σ v) = wordSeriesSubst (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ) (magnusCoordHandleWords p μ v) := by
  have hM := isMagnusSeries_magnusCoordHandleWords hμ
  have hidx := hH.2.2.1
  have hAct := hH.2.2.2.2.1
  have hPicZeroTorsionFree := AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis_atEveryPrime p H0 V ρ g m α β x e hH
  have ha := magnusImageSubOne_nil (ρ := ρ) hM σ
  have hone := magnus_one_eq_wordSeriesOne hM
  have h1 : wordSeriesSubst (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ) (magnusCoordHandleWords p μ 1) = magnusCoordHandleWords p μ 1 := by
    rw [hone, wordSeriesSubst_one]
  let K : Subgroup (⊤ : Subgroup V) :=
    { carrier := {v | magnusCoordHandleWords p μ (ρ σ (v : V)) =
        wordSeriesSubst (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ) (magnusCoordHandleWords p μ (v : V))}
      mul_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, map_mul] at hu hv ⊢
        rw [hM.2.2.1, hM.2.2.1, hu, hv, wordSeriesSubst_mul ha]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one, h1]
      inv_mem' := by
        intro v hv
        simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv, map_inv] at hv ⊢
        refine wordSeriesMul_left_cancel (x := magnusCoordHandleWords p μ (ρ σ (v : V))) (hM.2.1 _) ?_
        rw [← hM.2.2.1, mul_inv_cancel, hv, ← wordSeriesSubst_mul ha, ← hM.2.2.1, mul_inv_cancel,
          h1] }
  have hρc : Continuous fun v : V => ρ σ v :=
    hAct.comp (Continuous.prodMk continuous_const continuous_id)
  have hKc : IsClosed (K : Set (⊤ : Subgroup V)) := by
    refine isClosed_eq ?_ ?_
    · exact continuous_pi fun w => (hM.1 w).comp (hρc.comp continuous_subtype_val)
    · refine continuous_pi fun w => ?_
      show Continuous fun v : (⊤ : Subgroup V) => ∑ u ∈ wordsLengthLe (g * 2) w.length,
        magnusCoordHandleWords p μ (v : V) u * wordSeriesProd (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ) u w
      exact continuous_finsetSum _ fun u _ =>
        ((hM.1 u).comp continuous_subtype_val).mul continuous_const
  have hgK : ∀ i, bs α β x i ∈ K := by
    intro i
    show magnusCoordHandleWords p μ (ρ σ (bs α β x i : V)) =
      wordSeriesSubst (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ) (magnusCoordHandleWords p μ (bs α β x i : V))
    refine Fin.addCases (fun j => ?_) (fun c => ?_) i
    · rw [bs_ab_eq_basis, hM.2.2.2 j, wordSeriesSubst_gen ha]
      funext w
      simp only [magnusImageSubOne]
      ring
    · rw [bs_cu_eq_castSucc, magnusCoordHandleWords_act_cusp_atEveryPrime hH hμ, reducedMagnus_cusp hμ, wordSeriesSubst_one]
  exact mem_closed_subgroup_of_contains_free_basis p hidx isOpen_univ hPicZeroTorsionFree K hKc hgK ⟨v, Subgroup.mem_top v⟩

theorem wordSeriesSubst_magnusImageSubOne_prod_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) (hμ : IsMagnusSeries₂ p (bs α β x) μ) (σ τ : H0) :
    ∀ u, wordSeriesSubst (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ)
        (wordSeriesProd (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) τ) u) =
      wordSeriesProd (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) (σ * τ)) u
  | [] => wordSeriesSubst_one _
  | i :: u => by
    simp only [wordSeriesProd]
    rw [wordSeriesSubst_mul (magnusImageSubOne_nil (isMagnusSeries_magnusCoordHandleWords hμ) σ), wordSeriesSubst_magnusImageSubOne_prod_atEveryPrime hH hμ σ τ u]
    congr 1
    have : magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) τ i =
      magnusCoordHandleWords p μ (ρ τ (surfaceBasisTop (gn α β) i : V)) - wordSeriesOne := rfl
    rw [this, wordSeriesSubst_sub, wordSeriesSubst_one, ← magnusCoordHandleWords_act_atEveryPrime hH hμ]
    funext w
    simp only [magnusImageSubOne, Pi.sub_apply, map_mul, MulAut.mul_apply]

theorem ab_act_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) (hμ : IsMagnusSeries₂ p (bs α β x) μ) (n : ℕ) :
    isMagnusCoordAction p ρ (magnusCoordHandleWords p μ) n (SurfaceCoordinateActionMatrix p H0 ρ α β μ n) := by
  have hM := isMagnusSeries_magnusCoordHandleWords hμ
  have hH0 := hH.2.1
  have hAct := hH.2.2.2.2.1
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ v w
    simp only [SurfaceCoordinateActionMatrix, magnusActionMatrix, dif_pos σ.2, Matrix.of_apply, Subtype.coe_eta]
    rw [magnusCoordHandleWords_act_atEveryPrime hH hμ σ v]
    show ∑ u ∈ wordsLengthLe (g * 2) w.1.length,
      magnusCoordHandleWords p μ v u * wordSeriesProd (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ) u w.1 = _
    rw [sum_Wd w (magnusCoordHandleWords p μ v) (wordSeriesProd (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) σ))
      (fun u hu => wordSeriesProd_low (magnusImageSubOne_nil hM σ) u w.1 hu) ?_]
    · exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    · have : w.1 ≠ [] := by
        intro h0; have := w.2.1; rw [h0] at this; simp at this
      simp [wordSeriesProd, wordSeriesOne, this]
  · intro σ w w' hl
    by_cases hσ : σ ∈ H0
    · simp only [SurfaceCoordinateActionMatrix, magnusActionMatrix, dif_pos hσ, Matrix.of_apply]
      exact wordSeriesProd_low (magnusImageSubOne_nil hM _) _ _ hl
    · simp only [SurfaceCoordinateActionMatrix, magnusActionMatrix, dif_neg hσ]
      exact Matrix.one_apply_ne (fun h0 => by rw [h0] at hl; exact lt_irrefl _ hl)
  · intro σ hσ τ hτ
    ext w w'
    simp only [SurfaceCoordinateActionMatrix, magnusActionMatrix, dif_pos hσ, dif_pos hτ, dif_pos (H0.mul_mem hσ hτ), Matrix.of_apply,
      Matrix.mul_apply]
    have e0 : (⟨σ * τ, H0.mul_mem hσ hτ⟩ : H0) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
    rw [e0, ← wordSeriesSubst_magnusImageSubOne_prod_atEveryPrime hH hμ]
    show ∑ u ∈ wordsLengthLe (g * 2) w.1.length, _ * _ = _
    rw [sum_Wd w (wordSeriesProd (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) ⟨τ, hτ⟩) w'.1)
      (wordSeriesProd (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) ⟨σ, hσ⟩))
      (fun u hu => wordSeriesProd_low (magnusImageSubOne_nil hM _) u w.1 hu)
      (by rw [wordSeriesProd_low (magnusImageSubOne_nil hM _) w'.1 [] (by exact w'.2.1), zero_mul])]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  · intro k
    have hev : ∀ iu : Fin (g * 2) × {u : List (Fin (g * 2)) // u.length ≤ n},
        ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ hσ : σ ∈ H0, (p : ℤ_[p]) ^ k ∣
          (fun τ : H0 => magnusCoordHandleWords p μ (ρ τ (surfaceBasisTop (gn α β) iu.1 : V)) iu.2.1) ⟨σ, hσ⟩ -
          (fun τ : H0 => magnusCoordHandleWords p μ (ρ τ (surfaceBasisTop (gn α β) iu.1 : V)) iu.2.1) 1 := by
      intro iu
      have hc : Continuous fun τ : H0 => magnusCoordHandleWords p μ (ρ τ (surfaceBasisTop (gn α β) iu.1 : V)) iu.2.1 :=
        (hM.1 iu.2.1).comp (hAct.comp (Continuous.prodMk continuous_id continuous_const))
      exact eventually_pow_dvd_sub_apply_one p hH0 _ hc k
    have : Finite {u : List (Fin (g * 2)) // u.length ≤ n} :=
      Set.Finite.to_subtype (List.finite_length_le _ n)
    filter_upwards [Filter.eventually_all.2 hev] with σ hall hσ i j
    simp only [SurfaceCoordinateActionMatrix, magnusActionMatrix, dif_pos hσ, Matrix.of_apply, Matrix.one_apply]
    have hc : ∀ l, wordSeriesCongMod ((p : ℤ_[p]) ^ k) n (magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) ⟨σ, hσ⟩ l)
        (wordSeriesX l) := by
      intro l u hu
      have h2 := hall ⟨l, ⟨u, hu⟩⟩ hσ
      simp only [map_one, MulAut.one_apply, hM.2.2.2 l] at h2
      rw [gen1_eq] at h2
      have e2 : magnusImageSubOne p (gn α β) ρ (magnusCoordHandleWords p μ) ⟨σ, hσ⟩ l u - wordSeriesX l u =
          magnusCoordHandleWords p μ (ρ ⟨σ, hσ⟩ (surfaceBasisTop (gn α β) l : V)) u - (wordSeriesOne u + wordSeriesX l u) := by
        simp only [magnusImageSubOne]; ring
      rw [e2]; exact h2
    have h3 := wordSeriesProd_cong hc j.1 i.1 i.2.2
    rw [wordSeriesProd_X] at h3
    by_cases hij : i = j
    · rw [if_pos hij]; rw [if_pos (congrArg Subtype.val hij)] at h3; exact h3
    · rw [if_neg hij]; rw [if_neg (fun h0 => hij (Subtype.ext h0))] at h3; exact h3

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
