import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem closure_joint_param_fibre_product {κ Γ B : Type} {A : κ → Type} [∀ k, TopologicalSpace (A k)] [∀ k, CompactSpace (A k)]
    [TopologicalSpace B] [T2Space B] [Nonempty Γ] (J : ∀ k, Γ → A k → Prop) (f : ∀ k, A k → B)
    (hf : ∀ k, Continuous (f k))
    (h1 : ∀ k l γ q q', J k γ q → J l γ q' → f k q = f l q')
    (h2 : ∀ k, Set.InjOn (f k) (closure {q | ∃ γ, J k γ q}))
    (h3 : (⋂ k, closure {ρ | ∃ γ q, J k γ q ∧ ρ = f k q}) ⊆
      closure {ρ | ∃ γ, ∀ k, ∃ q, J k γ q ∧ ρ = f k q}) :
    closure {q : ∀ k, A k | ∃ γ, ∀ k, J k γ (q k)} =
      {q | (∀ k, q k ∈ closure {q | ∃ γ, J k γ q}) ∧ ∀ k l, f k (q k) = f l (q l)} := by
  have hs : closure {q : ∀ k, A k | ∃ γ, ∀ k, J k γ (q k)} ⊆
      {q | (∀ k, q k ∈ closure {q | ∃ γ, J k γ q}) ∧ ∀ k l, f k (q k) = f l (q l)} := by
    intro q hq
    refine ⟨fun k => map_mem_closure (continuous_apply k) hq (fun a ⟨γ, h⟩ => ⟨γ, h k⟩), fun k l => ?_⟩
    exact closure_minimal (t := {a : ∀ k, A k | f k (a k) = f l (a l)}) 
      (by rintro a ⟨γ, h⟩; exact h1 k l γ _ _ (h k) (h l))
      (isClosed_eq ((hf k).comp (continuous_apply k)) ((hf l).comp (continuous_apply l))) hq
  refine hs.antisymm ?_
  rintro q ⟨hq, he⟩
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k0⟩⟩
  · exact subset_closure ⟨Classical.arbitrary Γ, fun k => hκ.elim k⟩
  have hρ := h3 (a := f k0 (q k0)) (Set.mem_iInter.2 fun k => by
    rw [he k0 k]
    exact map_mem_closure (hf k) (hq k) (fun a ⟨γ, h⟩ => ⟨γ, a, h, rfl⟩))
  have hc : IsClosed ((fun a : ∀ k, A k => f k0 (a k0)) ''
      closure {q : ∀ k, A k | ∃ γ, ∀ k, J k γ (q k)}) :=
    (isClosed_closure.isCompact.image ((hf k0).comp (continuous_apply k0))).isClosed
  obtain ⟨a, ha, hak⟩ := closure_minimal (by
    rintro ρ ⟨γ, h⟩
    choose a ha using h
    exact ⟨a, subset_closure ⟨γ, fun k => (ha k).1⟩, (ha k0).2.symm⟩) hc hρ
  have : a = q := funext fun k => h2 k ((hs ha).1 k) (hq k)
    (((hs ha).2 k k0).trans (Eq.trans hak (he k0 k)))
  exact this ▸ ha

end PadicSections.GrothendieckTeichmullerTheory.R
