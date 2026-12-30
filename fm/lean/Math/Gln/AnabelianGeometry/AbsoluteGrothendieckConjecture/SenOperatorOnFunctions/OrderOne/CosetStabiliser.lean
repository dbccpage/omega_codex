import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InvarianceStatement
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tgt_cont {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (e : F → ℂ_[p]) (he : ∀ v ∈ V, ∀ y, e (v * y) = e y) : Continuous e := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h : e =ᶠ[𝓝 y] fun _ => e y := by
    filter_upwards [(hV.preimage (continuous_mul_const y⁻¹)).mem_nhds (by simp [V.one_mem])] with z hz
    simpa [mul_assoc] using he _ hz y
  exact continuousAt_const.congr h.symm

theorem mem_Pol_one_of_left_invariant {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (e : F → ℂ_[p])
    (he : ∀ v ∈ V, ∀ y, e (v * y) = e y) (hc : Continuous e) : e ∈ Pol p V 1 := by
  refine ⟨hc, fun l hl hlen y => ?_⟩
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp [dif, he v (hl v (by simp))]

theorem tgt_grp {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ H0 ∧ ∀ σ ∈ K, ∀ y, ac p ρ σ y * y⁻¹ ∈ V := by
  let S : Subgroup H0 :=
    { carrier := {σ | ∀ y, ρ σ y * y⁻¹ ∈ V}
      mul_mem' := by
        intro σ τ hσ hτ y
        show ρ (σ * τ) y * y⁻¹ ∈ V
        rw [map_mul, MulAut.mul_apply]
        have h := V.mul_mem (hσ (ρ τ y)) (hτ y)
        simpa [mul_assoc] using h
      one_mem' := by
        intro y
        show ρ 1 y * y⁻¹ ∈ V
        simp [V.one_mem]
      inv_mem' := by
        intro σ hσ y
        show ρ σ⁻¹ y * y⁻¹ ∈ V
        have e1 : ρ σ (ρ σ⁻¹ y) = y := by
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        have h := V.inv_mem (hσ (ρ σ⁻¹ y))
        rw [e1] at h
        simpa using h }
  have hP : IsOpen {q : H0 × F | ρ q.1 q.2 * q.2⁻¹ ∈ V} :=
    hV.preimage (hA.mul continuous_snd.inv)
  obtain ⟨u, v, hu, -, h1u, hv, huv⟩ := generalized_tube_lemma (s := ({1} : Set H0)) (t := Set.univ) isCompact_singleton isCompact_univ hP
    (by rintro ⟨σ, y⟩ ⟨hσ, -⟩; simp only [Set.mem_singleton_iff] at hσ; subst hσ; simp)
  have hSu : u ⊆ (S : Set H0) := fun σ hσ y => by
    have h := huv (Set.mk_mem_prod hσ (hv (Set.mem_univ y)))
    exact h
  have hSo : IsOpen (S : Set H0) :=
    S.isOpen_of_mem_nhds (Filter.mem_of_superset (hu.mem_nhds (h1u rfl)) hSu)
  refine ⟨S.map H0.subtype, ?_, Subgroup.map_subtype_le S, ?_⟩
  · rw [Subgroup.coe_map]
    exact hH0.isOpenMap_subtype_val _ hSo
  · rintro _ ⟨τ, hτ, rfl⟩ y
    unfold ac
    rw [dif_pos (show H0.subtype τ ∈ H0 from τ.2)]
    exact hτ y

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
