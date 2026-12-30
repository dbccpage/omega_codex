import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields

def KM' : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (H : Subgroup (Ω ≃ₐ[F] Ω))
  (κ : H →* Ωˣ), IsLocallyConstant κ → (∀ h g : H, (g : Ω ≃ₐ[F] Ω) (κ h : Ω) = κ h) →
  ∃ r : Ω, r ≠ 0 ∧ ∀ g : H, (g : Ω ≃ₐ[F] Ω) r = (κ g : Ω) * r

example : KM' ↔ KummerResolvents :=
  ⟨fun h F Ω _ _ _ _ _ H κ h1 h2 => h F Ω H κ h1 fun a b => h2 b a, fun h F Ω _ _ _ _ _ H κ h1 h2 => h F Ω H κ h1 fun a b => h2 b a⟩

theorem km : KummerResolvents := by
  intro F Ω _ _ _ _ _ H κ hκ hfix
  obtain ⟨E, hE, hk⟩ : ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ ∀ g : H, g.1 ∈ E.fixingSubgroup → κ g = 1 := by
    obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 (hκ {1})
    have h1 : (1 : H) ∈ Subtype.val ⁻¹' U := by rw [e]; simp
    obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff F Ω U).1 (hU.mem_nhds h1)
    refine ⟨E, hE, fun g hg => ?_⟩
    have : g ∈ Subtype.val ⁻¹' U := hs hg
    rwa [e] at this
  let N : Subgroup H := E.fixingSubgroup.subgroupOf H
  let ρ : H ⧸ N → (E →ₐ[F] Ω) := fun q => (q.out.1 : Ω →ₐ[F] Ω).comp E.val
  have hρ : Function.Injective ρ := by
    intro q q' e
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.2 ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
    have : q.out.1 x = q'.out.1 x := DFunLike.congr_fun e ⟨x, hx⟩
    change q.out.1.symm (q'.out.1 x) = x
    rw [← this, AlgEquiv.symm_apply_apply]
  haveI : Finite (H ⧸ N) := Finite.of_injective ρ hρ
  letI := Fintype.ofFinite (H ⧸ N)
  have li := (linearIndependent_monoidHom E Ω).comp (fun q => ((ρ q : E →ₐ[F] Ω) : E →* Ω))
    (fun q q' e => hρ (AlgHom.ext fun x => DFunLike.congr_fun e x))
  obtain ⟨y, hy⟩ : ∃ y : E, ∑ q : H ⧸ N, ((κ q.out)⁻¹ : Ωˣ) * q.out.1 (y : Ω) ≠ 0 := by
    by_contra hn
    push Not at hn
    have := Fintype.linearIndependent_iff.1 li (fun q => ((κ q.out)⁻¹ : Ωˣ)) (by
      funext y
      rw [Finset.sum_apply]
      exact hn y) ((1 : H) : H ⧸ N)
    exact Units.ne_zero _ this
  refine ⟨_, hy, fun g => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g) fun q : H ⧸ N => ((κ q.out)⁻¹ : Ωˣ) * q.out.1 (y : Ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (g * q.out)
  have e : (MulAction.toPerm g q : H ⧸ N) = ((g * q.out : H) : H ⧸ N) := (MulAction.Quotient.mk_smul_out N g q).symm
  have h1 : κ n = 1 := hk n (Subgroup.mem_subgroupOf.1 n.2)
  have h2 : n.1.1 (y : Ω) = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_subgroupOf.1 n.2) y y.2
  rw [e, hn, map_mul, ← map_inv, hfix, map_inv, map_mul, map_mul, h1, mul_one]
  change _ = _ * (_ * g.1 (q.out.1 (n.1.1 (y : Ω))))
  rw [h2, ← mul_assoc, ← Units.val_mul]
  congr 2
  rw [mul_inv, mul_inv_cancel_left]

end FinitelyGeneratedFields
end ProPGrothendieck
