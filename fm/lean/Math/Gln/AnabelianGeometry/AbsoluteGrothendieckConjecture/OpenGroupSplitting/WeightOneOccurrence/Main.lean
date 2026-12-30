import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.WeightZeroVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TwoCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound

variable (p : ℕ) [Fact p.Prime]

def oneCuspWeightZeroNotSpanning : Prop := AbsoluteGrothendieck.SenSplittingMarkedGroup.TateTwistNoInvariants p → ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V]
    [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (ρ : H1 →* MulAut V) (g : ℕ) (α β : Fin g → V) (y : Fin 1 → V), MarkedGaloisHypotheses p H1 V ρ α β y →
    ∀ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H1 →
    (∀ φ : V → ℂ_[p], Continuous φ → (∀ u v, φ (u * v) = φ u + φ v) →
      φ ∈ Submodule.span ℂ_[p] {ψ : V → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧
        ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H → ∀ v, ψ (ρ σ v) = (σ : padicInertiaSubgroup p) • ψ v}) → False

theorem weightOneOccurs_of_one_cusp (cupProductCompat : oneCuspWeightZeroNotSpanning p) : AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccursOfTateVanishing p := by
  intro hT H0 F _ _ _ _ _ _ ρ g n α β x hM hW c0 hc V hVo
  by_contra hne
  push Not at hne
  have hno : ∀ φ ∈ HomsOfWeight₂ p ρ V 1, φ = 0 := hne
  have hp2 : p ≠ 2 := hM.1.1
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨g', m, α', β', y, hMS, hCO, -⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x hM.1.2.2.1 hM.2.1 V hVo c0
  obtain ⟨H1, h10, ρ1, hρ1, hM1, -, -⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup p H0 F ρ g n α β x hM V g' (m + 1) α' β' y hVo hMS hCO
  obtain ⟨H, hH, hHH0, -, hdec⟩ := hM.1.2.2.2.2.2 V hVo
  have hH1o : IsOpen (H1 : Set (padicInertiaSubgroup p)) := hM1.1.2.1
  have hkill : ∀ c, ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ (y c) = 0 := by
    intro c φ hφ
    obtain ⟨e, he, he1, hme⟩ := hM1.2.2 c
    refine hom_marked_eq_zero_of_no_weight_one hT hp2 ρ hW V hVo hH hH1o hHH0 hdec hno (y c) e he he1 ?_ φ hφ
    intro σ hσ
    obtain ⟨t, ht⟩ := hme ⟨σ, hσ⟩
    refine ⟨t, ?_⟩
    have h2 := congrArg Subtype.val ht
    rw [hρ1] at h2
    exact h2
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    refine cupProductCompat hT H1 V ρ1 g' α' β' y hM1 (H ⊓ H1) (by rw [Subgroup.coe_inf]; exact hH.inter hH1o)
      inf_le_right ?_
    intro φ hφc hφa
    obtain ⟨k0, c, ψ, k, hψ, rfl⟩ := hdec φ ⟨hφc, hφa⟩
    have hfun : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
      funext u; simp [Finset.sum_apply]
    rw [hfun]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    by_cases hz : ψ i = 0
    · rw [hz]; exact Submodule.zero_mem _
    rcases hW V H (k i) (ψ i) hVo hH hHH0 hz (hψ i) with hk | hk
    · refine Submodule.subset_span ⟨(hψ i).1.1, (hψ i).1.2, fun σ hσ v => ?_⟩
      have hmem : ρ ⟨σ, h10 σ.2⟩ (v : F) ∈ V := by rw [← hρ1]; exact (ρ1 σ v).2
      have h2 := (hψ i).2 ⟨σ, h10 σ.2⟩ hσ.1 v hmem
      rw [hk] at h2
      have h3 : ρ1 σ v = ⟨ρ ⟨σ, h10 σ.2⟩ (v : F), hmem⟩ := Subtype.ext (hρ1 σ v)
      rw [h3, h2]
      simp
    · exact absurd (hno (ψ i) ⟨H, hH, hHH0, by rw [← hk]; exact hψ i⟩) hz
  · obtain ⟨-, R, b, μ, hb, hμ⟩ := (AbsoluteGrothendieck.SenOperatorOnFunctions.Top.senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c0 hc).2.2 V hVo
    obtain ⟨i, hi⟩ := exists_magnus_coordinate_length_one_ne_zero α' β' y hMS hm1 b μ hb hμ
    have hφ : isContinuousHomToCp p V fun v => (rankOneBaseCp p).ι (μ v [i]) :=
      ⟨(rankOneBaseCp p).ι_cont.comp (hμ.1 [i]), fun u v => by simp only [magnus_length_one_add hμ, map_add]⟩
    have h0 := hkill 0 _ hφ
    exact hi (AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.injective_rankOneBaseCp_iota p (h0.trans (map_zero _).symm))

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
