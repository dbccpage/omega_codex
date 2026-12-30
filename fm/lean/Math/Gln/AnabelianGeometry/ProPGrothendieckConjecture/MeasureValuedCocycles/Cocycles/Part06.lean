import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

theorem kummer_intermediate_field : KummerIntermediateField := by
  intro K Ω _ _ _ _ _ F a ha hc
  classical
  generalize F.fixingSubgroup = H at hc ⊢
  have h1 : (a 1 : Ω) = 1 := by
    have := hc 1 H.one_mem 1 H.one_mem
    rw [mul_one, AlgEquiv.one_apply] at this
    exact (mul_eq_left₀ (a 1).ne_zero).1 this.symm
  obtain ⟨L, hL, hV⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 (ha.eventually_eq 1)
  have h2 : ∀ g ∈ H, ∀ g' ∈ H, (∀ z : L, g z = g' z) → (a g : Ω) = a g' := by
    intro g hg g' hg' h
    have h3 : a (g'⁻¹ * g) = a 1 := hV (show g'⁻¹ * g ∈ L.fixingSubgroup from
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => by
        rw [AlgEquiv.mul_apply, h ⟨z, hz⟩, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    have := hc g' hg' _ (H.mul_mem (H.inv_mem hg') hg)
    rw [mul_inv_cancel_left, h3, h1, map_one, mul_one] at this
    exact this
  let S := {s : L →ₐ[K] Ω // ∃ g ∈ H, ∀ z : L, s z = g z}
  haveI : Fintype S := Fintype.ofFinite S
  choose r hr hs using fun s : S => s.2
  have hli : LinearIndependent Ω fun s : S => s.1.toLinearMap :=
    (linearIndependent_algHom_toLinearMap K L Ω).comp _ Subtype.val_injective
  have hne : ∃ c : L, ∑ s : S, (a (r s) : Ω) * s.1 c ≠ 0 := by
    by_contra h
    push Not at h
    have := Fintype.linearIndependent_iff.1 hli (fun s => a (r s)) (by
      ext c
      simpa [LinearMap.sum_apply] using h c) ⟨L.val, 1, H.one_mem, fun _ => rfl⟩
    exact (a _).ne_zero this
  obtain ⟨c, hb⟩ := hne
  refine ⟨_, inv_ne_zero hb, fun g hg => ?_⟩
  let e : S → S := fun s => ⟨(g : Ω →ₐ[K] Ω).comp s.1, g * r s, H.mul_mem hg (hr s), fun z => by simp [hs]⟩
  have he : Function.Bijective e := Finite.injective_iff_bijective.1 fun s t h => Subtype.ext <| AlgHom.ext fun z =>
    g.injective (congrArg (fun u : S => u.1 z) h)
  have h4 : (a g : Ω) * g (∑ s : S, (a (r s) : Ω) * s.1 c) = ∑ s : S, (a (r s) : Ω) * s.1 c := by
    rw [map_sum, Finset.mul_sum, ← he.sum_comp fun s => (a (r s) : Ω) * s.1 c]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, ← mul_assoc, ← hc g hg _ (hr s), h2 _ (hr (e s)) _ (H.mul_mem hg (hr s)) fun z => by rw [← hs]; simp [e, hs]]
    rfl
  rw [map_inv₀]
  conv_rhs => rw [← h4]
  rw [mul_inv, mul_inv_cancel_left₀ (a g).ne_zero]
end ProPGrothendieck.MeasureValuedCocycles
