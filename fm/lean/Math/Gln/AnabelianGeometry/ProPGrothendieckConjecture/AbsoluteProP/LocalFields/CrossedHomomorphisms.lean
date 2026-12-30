import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
theorem exists_coboundary_of_locallyConstant_crossedMap {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (H : Subgroup (Ω ≃ₐ[F] Ω)) (b : H → Ωˣ) (c : IsLocallyConstant b) (m : ∀ x y, (b (x * y) : Ω) = b x * x.1 (b y)) :
    ∃ r ≠ 0, ∀ g : H, g.1 r = b g * r := by
  obtain ⟨E, hE, hk⟩ : ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ ∀ g : H, g.1 ∈ E.fixingSubgroup → b g = 1 := by
    obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 (c {1})
    have h1 : (1 : H) ∈ Subtype.val ⁻¹' U := e.ge (by simpa using m 1 1)
    obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff F Ω U).1 (hU.mem_nhds h1)
    exact ⟨E, hE, fun g hg => e.le (hs hg)⟩
  let N : Subgroup H := E.fixingSubgroup.subgroupOf H
  let ρ : H ⧸ N → (E →ₐ[F] Ω) := fun q => (q.out.1 : Ω →ₐ[F] Ω).comp E.val
  have hρ : Function.Injective ρ := by
    intro q q' e
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => q.out.1.symm_apply_eq.2 (DFunLike.congr_fun e ⟨x, hx⟩).symm
  have : Finite (H ⧸ N) := Finite.of_injective ρ hρ
  let _ := Fintype.ofFinite (H ⧸ N)
  have li := (linearIndependent_monoidHom E Ω).comp (fun q => ((ρ q : E →ₐ[F] Ω) : E →* Ω)) fun q q' e => hρ (AlgHom.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨y, hy⟩ : ∃ y : E, ∑ q : H ⧸ N, (b q.out : Ω)⁻¹ * q.out.1 (y : Ω) ≠ 0 := by
    by_contra! hn
    exact inv_ne_zero (Units.ne_zero _) (Fintype.linearIndependent_iff.1 li (fun q => (b q.out : Ω)⁻¹) (funext fun y => (Finset.sum_apply ..).trans (hn y)) ((1 : H) : H ⧸ N))
  refine ⟨_, hy, fun g => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g) fun q : H ⧸ N => (b q.out : Ω)⁻¹ * q.out.1 (y : Ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (g * q.out)
  have e : (MulAction.toPerm g q : H ⧸ N) = ((g * q.out : H) : H ⧸ N) := (MulAction.Quotient.mk_smul_out N g q).symm
  have h2 : n.1.1 (y : Ω) = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_subgroupOf.1 n.2) y y.2
  rw [e, hn, m, m, hk n n.2, Units.val_one, map_one, mul_one, mul_inv, ← mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero _), map_mul, map_inv₀]
  exact congrArg (fun z => _ * g.1 (q.out.1 z)) h2.symm
theorem crossedMapsAreCoboundaries_holds : CrossedMapsAreCoboundaries := fun p _ H _ b c => by
  obtain ⟨r, o, e⟩ := exists_coboundary_of_locallyConstant_crossedMap H b c.1 fun x y => congrArg Units.val (c.2 x y)
  exact ⟨.mk0 r o, fun g => eq_div_iff_mul_eq'.2 (Units.ext (e g).symm)⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
