import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part09

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
theorem eventually_nhds_one_fixed_of_isOpen {p : ℕ} [Fact p.Prime] {Ω F Γ : Type} [Field Ω] [Field F] [Algebra Ω F] [Group Γ] [TopologicalSpace Γ] {r : ℕ} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut F} {i z}
    (h : IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) : ∀ᶠ e in nhds 1, σ e i = i ∧ a e i z = z := h.1.mem_nhds ⟨by simp, (a 1 i).injective (by simpa using (h.2 1 1).symm)⟩
theorem exists_retract_intertwining_of_sy {p : ℕ} [Fact p.Prime] {Ω F Γ J : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Finite J] {D : J → IntermediateField Ω F} {ϖ : Γ → Ω → Ω} {σ : Γ →* Equiv.Perm J} {a : Γ → J → ConstantPreservingAutomorphisms Ω F}
    (cv : ∀ i, Cv (D i) ∅) (a1 : ∀ e i c, (a e i).1.2 c = ϖ e c) (a3 : ∀ e i z, (a e i).1.1 z ∈ D (σ e i) ↔ z ∈ D i) (a4 : ∀ e e' i, ∀ z ∈ D i, (a (e' * e) i).1.1 z = (a e' (σ e i)).1.1 ((a e i).1.1 z)) (a5 : ∀ i, ∀ z ∈ D i, ∀ᶠ e in nhds 1, σ e i = i ∧ (a e i).1.1 z = z) :
    ∃ (n : ℕ) (C' : Fin n → IntermediateField Ω F) (ρ' : Γ →* End ℂ_[p] (CurveHomProduct p C')), IsSmoothCurveAction C' ϖ ρ' ∧ (∀ i, Cv (C' i) ∅) ∧ ∀ (r : ℕ) (C : Fin r → IntermediateField Ω F) (ι : Fin r → J), Function.Injective ι → (∀ j, C j = D (ι j)) →
      ∃ (i : CurveHomProduct p C →ₗ[ℂ_[p]] CurveHomProduct p C') (q : CurveHomProduct p C' →ₗ[ℂ_[p]] CurveHomProduct p C), q ∘ₗ i = .id ∧ (∀ B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C, i ∘ₗ B ∘ₗ q ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C') ∧ ∀ e, ((∀ j j', σ e (ι j) ≠ ι j') → q ∘ₗ ρ' e ∘ₗ i = 0) ∧
        ∀ g s b ρ, IsCurvePermutingAction C g s b ρ → (∀ j, (a e (ι j)).1.1 = b j) → (∀ j, σ e (ι j) = ι (s j)) → q ∘ₗ ρ' e = ρ ∘ₗ q ∧ ρ' e ∘ₗ i = i ∘ₗ ρ := by
  refine (exists_curveAction_finite_family (p := p) σ a cv a1 a3 a4 a5).imp fun n h => h.elim fun ε h => ⟨D ∘ ε, h.imp fun ρ' k => ⟨k.1, fun _ => cv _, fun r C ι inj e => ?_⟩⟩
  refine (subfamily_projection_inclusion_equivariant (p := p) (C := C) (C' := D ∘ ε) (ι := ε.symm ∘ ι) (ε.symm.injective.comp inj) (funext fun j => (e j).trans (congrArg D (ε.apply_symm_apply _).symm))).imp fun i => .imp fun q h => ⟨h.1, h.2.1, fun e => ?_⟩
  have s : ∀ j, ε.symm.permCongr (σ e) (ε.symm (ι j)) = ε.symm (σ e (ι j)) := fun j => congrArg (fun j => ε.symm (σ e j)) (ε.apply_symm_apply _)
  have := h.2.2 (ρ' e) (ε.symm.permCongr (σ e)) (fun k => (a e (ε k)).1.1) fun l j => k.2 e l j _ (ε.apply_symm_apply _)
  refine ⟨fun o => this.1 fun j j' t => o j j' (ε.symm.injective ((s j).symm.trans t)), fun g s' b ρ sy u v => this.2 g s' ρ ?_ fun j => (s j).trans (congrArg ε.symm (v j))⟩
  exact (funext fun j => (u j).symm.trans (congrArg (fun j => (a e j).1.1) (ε.apply_symm_apply _).symm) : b = (fun k => (a e (ε k)).1.1) ∘ ε.symm ∘ ι) ▸ sy
end ProPGrothendieck.MonodromyTensorLemmas.V
