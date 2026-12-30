import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial IntermediateField

theorem FixedByStabilizer.mem_adjoin_of_fixed_finiteDimensional {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (N : IntermediateField F Ω) [FiniteDimensional F N]
    (G : Subgroup Gal(Ω/F)) (st : ∀ a : Gal(Ω/F), ∀ z ∈ N, a z ∈ N)
    (h : ∀ z ∈ N, (∀ a ∈ G, a z = z) → z ∈ (⊥ : IntermediateField F Ω)) (Y : Set Ω) (hY : ∀ y ∈ Y, y ∈ N) (x : Ω) (xN : x ∈ N)
    (hx : ∀ a ∈ G, (∀ y ∈ Y, a y = y) → a x = x) : x ∈ adjoin F Y := by
  let Γ : Subgroup Gal(N/F) :=
    { carrier := {s | ∃ a ∈ G, ∀ z : N, (s z : Ω) = a z}
      mul_mem' := fun ⟨a, ha, p⟩ ⟨b, hb, q⟩ => ⟨a * b, G.mul_mem ha hb, fun z => (p _).trans (congrArg a (q z))⟩
      one_mem' := ⟨1, G.one_mem, fun _ => rfl⟩
      inv_mem' := fun {s} ⟨a, ha, p⟩ => ⟨a⁻¹, G.inv_mem ha, fun z => a.injective
        ((p _).symm.trans ((congrArg Subtype.val (s.apply_symm_apply z)).trans (a.apply_symm_apply z).symm))⟩ }
  have b : fixedField Γ = ⊥ := eq_bot_iff.2 fun z hz => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h z z.2 fun a ha => by
      let f : N →ₐ[F] N := ((a : Ω →ₐ[F] Ω).comp N.val).codRestrict N.toSubalgebra fun z => st a z z.2
      exact congrArg Subtype.val ((mem_fixedField_iff Γ z).1 hz
        (AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)) ⟨a, ha, fun _ => rfl⟩))
    exact mem_bot.2 ⟨c, Subtype.ext hc⟩
  have t : Γ = ⊤ := by rw [← fixingSubgroup_fixedField Γ, b, fixingSubgroup_bot]
  have : IsGalois F N := IsGalois.of_fixedField_eq_bot F N (t ▸ b)
  have k : (⟨x, xN⟩ : N) ∈ (adjoin F Y).comap N.val := by
    rw [← IsGalois.fixedField_fixingSubgroup ((adjoin F Y).comap N.val), mem_fixedField_iff]
    intro s hs
    obtain ⟨a, ha, p⟩ : s ∈ Γ := t ▸ Subgroup.mem_top s
    refine Subtype.ext ((p _).trans (hx a ha fun y hy => ?_))
    exact (p ⟨y, hY y hy⟩).symm.trans (congrArg Subtype.val
      ((IntermediateField.mem_fixingSubgroup_iff _ s).1 hs ⟨y, hY y hy⟩ (subset_adjoin F Y hy)))
  exact k

theorem mem_adjoin_of_fixed_by_stabilizer : HilbertianFields.MemAdjoinOfFixedByStabilizer := by
  intro F Ω _ _ _ G Y x h fin sY sx hx
  obtain ⟨T, hT⟩ : ∃ T : Set Ω, ∀ z, z ∈ T ↔ ∃ y ∈ insert x Y, minpoly F z = minpoly F y := ⟨setOf _, fun _ => Iff.rfl⟩
  have s0 : ∀ y ∈ insert x Y, IsSeparable F y := fun y hy => hy.elim (fun e => e ▸ sx) (sY y)
  have sT : ∀ z ∈ T, IsSeparable F z := fun z hz => by
    obtain ⟨y, hy, e⟩ := (hT z).1 hz
    have := s0 y hy
    unfold IsSeparable at this ⊢
    rwa [e]
  have fT : T.Finite := ((fin.insert x).biUnion fun y _ => (minpoly F y).rootSet_finite Ω).subset fun z hz => by
    obtain ⟨y, hy, e⟩ := (hT z).1 hz
    exact Set.mem_biUnion hy (mem_rootSet.2 ⟨minpoly.ne_zero (s0 y hy).isIntegral, e ▸ minpoly.aeval F z⟩)
  have : Finite T := fT
  have : FiniteDimensional F (adjoin F T) := finiteDimensional_adjoin fun z hz => (sT z hz).isIntegral
  have le : adjoin F T ≤ separableClosure F Ω := adjoin_le_iff.2 fun z hz => mem_separableClosure_iff.2 (sT z hz)
  refine FixedByStabilizer.mem_adjoin_of_fixed_finiteDimensional (adjoin F T) G (fun a => ?_) (fun z hz => h z (mem_separableClosure_iff.1 (le hz))) Y
    (fun y hy => subset_adjoin F T ((hT y).2 ⟨y, Or.inr hy, rfl⟩)) x (subset_adjoin F T ((hT x).2 ⟨x, Or.inl rfl, rfl⟩)) hx
  have : adjoin F T ≤ (adjoin F T).comap (a : Ω →ₐ[F] Ω) := adjoin_le_iff.2 fun z hz => by
    obtain ⟨y, hy, e⟩ := (hT z).1 hz
    exact subset_adjoin F T ((hT (a z)).2 ⟨y, hy, (minpoly.algEquiv_eq a z).trans e⟩)
  exact fun z hz => this hz

end HilbertianFields.HilbertianProofs
