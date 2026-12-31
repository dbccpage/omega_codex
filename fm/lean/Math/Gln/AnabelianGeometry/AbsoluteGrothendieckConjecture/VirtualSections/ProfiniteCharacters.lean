import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualSections.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.InducedRepresentations.CupProductRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.InducedRepresentations.InducedCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Main

namespace AbsoluteGrothendieck.VirtualSectionRetraction
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections Pointwise
open scoped Kronecker
noncomputable section

instance instProfiniteGG (k : Type) [Field k] [NumberField k] : Pf (GG k) := {}
instance instProfinitePP (k : Type) [Field k] [NumberField k] : Pf (PP k) := {}

variable {P G : Type} [Group P] [TopologicalSpace P] [Group G] [TopologicalSpace G]

theorem profinite_subgroup_of_isClosed [Pf P] {H : Subgroup P} (h : IsClosed (H : Set P)) : Pf H :=
  have : CompactSpace H := isCompact_iff_compactSpace.1 h.isCompact
  {}
theorem profinite_exists_open_normal_subset [Pf P] {W : Set P} (h : W ∈ nhds (1 : P)) :
    ∃ N : Subgroup P, N.Normal ∧ IsOpen (N : Set P) ∧ (N : Set P) ⊆ W := by
  obtain ⟨V, hV, ho, h1⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨N.toSubgroup, N.isNormal', N.isOpen', hN.trans hV⟩
theorem profinite_conj_of_conj_mod_open_normal [Pf P] {V : Subgroup P} (hV : IsClosed (V : Set P)) {d d' : P}
    (h : ∀ U : Subgroup P, U.Normal → IsOpen (U : Set P) → ∃ e ∈ V, ∃ u ∈ U, d' = e * d * e⁻¹ * u) :
    ∃ e ∈ V, d' = e * d * e⁻¹ := by
  have hc : IsClosed ((fun e => e * d * e⁻¹) '' (V : Set P)) :=
    (hV.isCompact.image (by fun_prop)).isClosed
  have : d' ∈ (fun e => e * d * e⁻¹) '' (V : Set P) := by
    rw [← hc.closure_eq, mem_closure_iff_nhds]
    intro W hW
    have h1 : (fun u => d' * u) ⁻¹' W ∈ nhds (1 : P) :=
      (continuous_const_mul d').continuousAt.preimage_mem_nhds (by simpa using hW)
    obtain ⟨U, hU, hUo, hs⟩ := profinite_exists_open_normal_subset h1
    obtain ⟨e, he, u, hu, rfl⟩ := h U hU hUo
    exact ⟨e * d * e⁻¹, by simpa using hs (U.inv_mem hu), e, he, rfl⟩
  obtain ⟨e, he, h2⟩ := this
  exact ⟨e, he, h2.symm⟩

theorem character_isLocallyConstant {θ : P → ℂ} (h : IsOpenKernelCharacter θ) : IsLocallyConstant θ := by
  obtain ⟨d, ρ, h1, e⟩ := h
  rw [funext e]; exact h1.comp Matrix.trace
theorem character_conj_invariant {θ : P → ℂ} (h : IsOpenKernelCharacter θ) (e d : P) : θ (e * d * e⁻¹) = θ d := by
  obtain ⟨n, ρ, -, hρ⟩ := h
  rw [hρ, hρ, map_mul, Matrix.trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
theorem character_comp_continuous {θ : G → ℂ} (h : IsOpenKernelCharacter θ) (f : P →* G) (hf : Continuous f) : IsOpenKernelCharacter (θ ∘ f) := by
  obtain ⟨n, ρ, h1, hρ⟩ := h
  exact ⟨n, ρ.comp f, h1.comp_continuous hf, fun g => hρ _⟩
theorem isCharacter_zero : IsOpenKernelCharacter (0 : P → ℂ) := ⟨0, 1, IsLocallyConstant.const 1, fun g => by simp⟩
theorem isCharacter_one : IsOpenKernelCharacter (1 : P → ℂ) := ⟨1, 1, IsLocallyConstant.const 1, fun g => by simp⟩
theorem isCharacter_add {θ η : P → ℂ} (h : IsOpenKernelCharacter θ) (h' : IsOpenKernelCharacter η) : IsOpenKernelCharacter (θ + η) := by
  obtain ⟨d, ρ, h1, e⟩ := h
  obtain ⟨d', ρ', h2, e'⟩ := h'
  let σ : P →* Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') ℂ :=
    { toFun := fun g => Matrix.fromBlocks (ρ g) 0 0 (ρ' g)
      map_one' := by simp
      map_mul' := fun g g' => by simp [Matrix.fromBlocks_multiply] }
  have := InducedRepresentations.isCh_trace_of_isLocallyConstant σ ((h1.prodMk h2).comp fun x => Matrix.fromBlocks x.1 0 0 x.2)
  convert this using 1
  funext g
  simp [σ, e, e', Matrix.trace, Fintype.sum_sum_type]
theorem isCharacter_mul {θ η : P → ℂ} (h : IsOpenKernelCharacter θ) (h' : IsOpenKernelCharacter η) : IsOpenKernelCharacter (θ * η) := by
  obtain ⟨d, ρ, h1, e⟩ := h
  obtain ⟨d', ρ', h2, e'⟩ := h'
  let σ : P →* Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ :=
    { toFun := fun g => ρ g ⊗ₖ ρ' g
      map_one' := by simp
      map_mul' := fun g g' => by simp [Matrix.mul_kronecker_mul] }
  have := InducedRepresentations.isCh_trace_of_isLocallyConstant σ ((h1.prodMk h2).comp fun x => x.1 ⊗ₖ x.2)
  convert this using 1
  funext g
  simp [σ, e, e', Matrix.trace_kronecker]
theorem virtualCharacter_of_isCharacter {θ : P → ℂ} (h : IsOpenKernelCharacter θ) : VCh θ := ⟨θ, 0, h, isCharacter_zero, by simp⟩
theorem virtualCharacter_isLocallyConstant {θ : P → ℂ} (h : VCh θ) : IsLocallyConstant θ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact (character_isLocallyConstant ha).sub (character_isLocallyConstant hb)
theorem virtualCharacter_conj_invariant {θ : P → ℂ} (h : VCh θ) (e d : P) : θ (e * d * e⁻¹) = θ d := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  simp [character_conj_invariant ha, character_conj_invariant hb]
theorem virtualCharacter_comp_continuous {θ : G → ℂ} (h : VCh θ) (f : P →* G) (hf : Continuous f) : VCh (θ ∘ f) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨_, _, character_comp_continuous ha f hf, character_comp_continuous hb f hf, rfl⟩
theorem virtualCharacter_neg {θ : P → ℂ} (h : VCh θ) : VCh (-θ) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨b, a, hb, ha, by simp⟩
theorem virtualCharacter_add {θ η : P → ℂ} (h : VCh θ) (h' : VCh η) : VCh (θ + η) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hb', rfl⟩ := h'
  exact ⟨_, _, isCharacter_add ha ha', isCharacter_add hb hb', by ring⟩
theorem virtualCharacter_sub {θ η : P → ℂ} (h : VCh θ) (h' : VCh η) : VCh (θ - η) := by
  rw [sub_eq_add_neg]; exact virtualCharacter_add h (virtualCharacter_neg h')
theorem virtualCharacter_mul {θ η : P → ℂ} (h : VCh θ) (h' : VCh η) : VCh (θ * η) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hb', rfl⟩ := h'
  exact ⟨_, _, isCharacter_add (isCharacter_mul ha ha') (isCharacter_mul hb hb'), isCharacter_add (isCharacter_mul ha hb') (isCharacter_mul hb ha'),
    by ring⟩
end
end AbsoluteGrothendieck.VirtualSectionRetraction
