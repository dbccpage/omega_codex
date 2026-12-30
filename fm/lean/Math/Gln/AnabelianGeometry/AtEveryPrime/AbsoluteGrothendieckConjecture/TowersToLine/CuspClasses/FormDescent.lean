import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormDescent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_weightOne_descent_to_cap_atEveryPrime {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}
    (hc : CapAtEveryPrime A A' U y0 π) (w : X.F → ℂ_[p]) (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A U) (hy : w y0 = 0) :
    ∃ w' : Y.F → ℂ_[p], w' ∈ WeightOneHomomorphismsAtEveryPrime A' (⊤ : Subgroup Y.F) ∧ ∀ u ∈ U, w u = w' (π u) := by
  obtain ⟨hU, hy0, hπc, hπm, hon, hker, -, -, hG, heq⟩ := hc
  obtain ⟨hwc, hwa, U0, hU0, hwg⟩ := hw
  have hUc : IsClosed (U : Set X.F) := U.isClosed_of_isOpen hU
  let Z : Subgroup X.F :=
    { carrier := U ∩ w ⁻¹' {0}
      one_mem' := ⟨U.one_mem, CU.additiveOn_apply_one₂ hwa⟩
      mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by
        change w (a * b) = 0
        rw [hwa a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
        change w a⁻¹ = 0
        rw [CU.additiveOn_apply_inv hwa ha.1, ha.2, neg_zero]⟩ }
  have hZ : (Subgroup.closure {z | ∃ f ∈ U, z = f * y0 * f⁻¹}).topologicalClosure ≤ Z := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
      (hwc.preimage_isClosed_of_isClosed hUc isClosed_singleton)
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨U.mul_mem (U.mul_mem hf hy0) (U.inv_mem hf), ?_⟩
    change w (f * y0 * f⁻¹) = 0
    rw [hwa _ (U.mul_mem hf hy0) _ (U.inv_mem hf), hwa _ hf _ hy0, CU.additiveOn_apply_inv hwa hf, hy]
    ring
  have hwd : ∀ u ∈ U, ∀ u' ∈ U, π u = π u' → w u = w u' := fun u hu u' hu' h => by
    have h1 : π (u⁻¹ * u') = 1 := by
      have h2 := hπm u hu _ (U.mul_mem (U.inv_mem hu) hu')
      rw [mul_inv_cancel_left, h] at h2
      exact left_eq_mul.mp h2
    have h3 : w (u⁻¹ * u') = 0 := (hZ ((hker _ (U.mul_mem (U.inv_mem hu) hu')).mp h1)).2
    rw [hwa _ (U.inv_mem hu) _ hu', CU.additiveOn_apply_inv hwa hu] at h3
    linear_combination -h3
  choose s hs hs' using hon
  have hw' : ∀ u ∈ U, w u = w (s (π u)) := fun u hu => hwd u hu _ (hs _) (hs' _).symm
  refine ⟨fun γ => w (s γ), ⟨Continuous.continuousOn ?_, fun a _ b _ => ?_, U0, hU0, fun u hu γ _ => ⟨trivial, ?_⟩⟩, hw'⟩
  · refine continuous_iff_isClosed.mpr fun C hC => ?_
    have h1 : (fun γ => w (s γ)) ⁻¹' C = π '' (U ∩ w ⁻¹' C) := by
      ext γ
      constructor
      · exact fun h => ⟨s γ, ⟨hs γ, h⟩, hs' γ⟩
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
        change w (s (π u)) ∈ C
        rwa [← hw' u h1]
    rw [h1]
    exact ((hwc.preimage_isClosed_of_isClosed hUc hC).isCompact.image_of_continuousOn
      (hπc.mono Set.inter_subset_left)).isClosed
  · change w (s (a * b)) = w (s a) + w (s b)
    rw [← hwa _ (hs a) _ (hs b)]
    exact hwd _ (hs _) _ (U.mul_mem (hs a) (hs b)) (by rw [hπm _ (hs a) _ (hs b), hs', hs', hs'])
  · obtain ⟨h1, h2⟩ := heq ⟨u, hG u.2⟩ u rfl (s γ) (hs γ)
    change w (s (A'.ρ1 u γ)) = _
    rw [hwd _ (hs _) _ h1 (by rw [h2, hs', hs'])]
    exact (hwg ⟨u, hG u.2⟩ hu _ (hs γ)).2

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
