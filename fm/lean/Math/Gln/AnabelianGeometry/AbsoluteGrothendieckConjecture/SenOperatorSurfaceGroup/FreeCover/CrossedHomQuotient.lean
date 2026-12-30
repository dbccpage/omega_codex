import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem crossedHomQuotient_holds : CrossedHomRelationDescent p := by
  intro F _ _ _ _ _ Ph _ _ _ _ _ pr R hcont hsurj hR V hV ψ _hψ
  have hq : Continuous (comapProjection pr V) :=
    Continuous.subtype_mk (hcont.comp continuous_subtype_val) _
  have hqs : Function.Surjective (comapProjection pr V) := by
    rintro ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := hsurj v
    exact ⟨⟨x, hv⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro φ ⟨h1, h2⟩
    refine ⟨h1.comp hq, fun v w => ?_⟩
    simp only [Function.comp_apply, map_mul, MonoidHom.comp_apply]
    exact h2 _ _
  · rintro φ' ⟨h1, h2⟩ h0
    have hwd : ∀ a b : V.comap pr, comapProjection pr V a = comapProjection pr V b → φ' a = φ' b := by
      intro a b hab
      have hab' : pr (a : Ph) = pr (b : Ph) := congrArg Subtype.val hab
      have hr : ((b⁻¹ * a : V.comap pr) : Ph) ∈ R := by
        rw [← hR]
        simp [hab']
      have h3 := h2 b (b⁻¹ * a)
      rw [mul_inv_cancel_left, h0 _ hr, mul_zero, add_zero] at h3
      exact h3
    let φ : V → ℂ_[p] := fun v => φ' (Function.surjInv hqs v)
    have hφ : φ' = φ ∘ comapProjection pr V := by
      funext a
      exact hwd _ _ (Function.surjInv_eq hqs _).symm
    have hVc : IsClosed (pr ⁻¹' (V : Set F)) :=
      (Subgroup.isClosed_of_isOpen V hV).preimage hcont
    have : CompactSpace (V.comap pr) := by
      have := isCompact_iff_compactSpace.mp hVc.isCompact
      exact this
    have hQ : IsQuotientMap (comapProjection pr V) := IsQuotientMap.of_surjective_continuous hqs hq
    have e : ∀ x, φ (comapProjection pr V x) = φ' x := fun x => (congrFun hφ x).symm
    refine ⟨φ, ⟨?_, ?_⟩, hφ⟩
    · rw [hQ.continuous_iff, ← hφ]
      exact h1
    · intro v w
      obtain ⟨a, rfl⟩ := hqs v
      obtain ⟨b, rfl⟩ := hqs w
      rw [← map_mul, e, e, e, h2]
      rfl

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
