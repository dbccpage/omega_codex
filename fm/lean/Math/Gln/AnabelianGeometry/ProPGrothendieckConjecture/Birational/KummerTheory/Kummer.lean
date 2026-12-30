import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem charactersAreKummer_holds : CharactersAreKummer := by
  intro _ _ F Ω _ _ _ _ _ S ψ cS oK fx
  have : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  have : CompactSpace S := isCompact_iff_compactSpace.1 cS.isCompact
  have : Finite (S ⧸ ψ.ker) := Subgroup.quotient_finite_of_isOpen _ oK
  have := Fintype.ofFinite (S ⧸ ψ.ker)
  let N : ClosedSubgroup (Ω ≃ₐ[F] Ω) := ⟨ψ.ker.map S.subtype, cS.isClosedEmbedding_subtypeVal.isClosedMap _ (ψ.ker.isClosed_of_isOpen oK)⟩
  let E := IntermediateField.fixedField N.1
  have k : ∀ s t : S, (s : S ⧸ ψ.ker) = t ↔ ∀ x : E, s.1 x = t.1 x := fun s t => by
    rw [QuotientGroup.eq, ← Subgroup.mem_map_iff_mem (f := S.subtype) Subtype.val_injective]
    change s.1⁻¹ * t.1 ∈ N.1 ↔ _
    rw [← InfiniteGalois.fixingSubgroup_fixedField N, IntermediateField.mem_fixingSubgroup_iff, Subtype.forall]
    exact forall₂_congr fun x _ => (s.1.symm_apply_eq (x := t.1 x) (y := x)).trans eq_comm
  let χ : S ⧸ ψ.ker → E →* Ω := fun q => (q.out.1 : Ω →* Ω).comp (E.val : E →* Ω)
  have li := (linearIndependent_monoidHom E Ω).comp χ fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    exact (k _ _).2 fun x => DFunLike.congr_fun e x
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => Units.ne_zero _ (Fintype.linearIndependent_iff.1 li (fun q => ((ψ q.out)⁻¹ : Ωˣ)) e 1)
  rw [Finset.sum_apply] at hx
  refine ⟨_, hx, fun g => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (g : S ⧸ ψ.ker)) _ _ fun q => ?_
  have e : ((g * q.out : S) : S ⧸ ψ.ker) = ((g : S ⧸ ψ.ker) * q).out := by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have e' : ψ (g * q.out) = ψ ((g : S ⧸ ψ.ker) * q).out := by
    have := QuotientGroup.eq.1 e
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  change g.1 (((ψ q.out)⁻¹ : Ωˣ) * q.out.1 x) = ψ g * (((ψ ((g : S ⧸ ψ.ker) * q).out)⁻¹ : Ωˣ) * ((g : S ⧸ ψ.ker) * q).out.1 x)
  rw [← e', ← (k _ _).1 e, map_mul g.1, ← map_inv, fx, ← mul_assoc, ← Units.val_mul, map_mul ψ, mul_inv, mul_inv_cancel_left, map_inv]
  rfl
end ProPGrothendieck.Birational₂
