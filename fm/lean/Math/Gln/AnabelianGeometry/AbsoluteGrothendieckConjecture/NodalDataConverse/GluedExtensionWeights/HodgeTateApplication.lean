import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
open AbsoluteGrothendieck.L0 (chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem homs_mem_span_weight_vectors (hHT : HT_Cut p) (hp : p ≠ 2) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [TotallyDisconnectedSpace E] (F : Subgroup E) [CompactSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
    (s : H0 →* E) (ρ : H0 →* MulAut F) (hρ : ∀ σ (f : F), ((ρ σ f : F) : E) = s σ * f * (s σ)⁻¹)
    (hA : isJointlyContinuousAction p H0 F ρ) (hP : ProP p F) (V : Subgroup F) (hV : IsOpen (V : Set F)) {g n : ℕ}
    {α β : Fin g → V} {y : Fin n → V} (hM : MarkSys p α β y) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (h0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V)
    (hMk : Marked p (restrictedActionHom p V ρ H h0 hK) y) {I : Type} [Finite I] (A : I → Subgroup F) (c : I → H0 →* E)
    (hc : ∀ a (σ : H0), (σ : padicInertiaSubgroup p) ∈ H → ∃ v : V, ((v : F) : E) = c a σ * (s σ)⁻¹)
    (hn : ∀ a σ, ∀ d ∈ A a, ∀ d' : F, (d' : E) = c a σ * d * (c a σ)⁻¹ → d' ∈ A a)
    (hw : ∀ a (φ : (A a).subgroupOf V → ℂ_[p]), isContinuousHomToCp p _ φ → φ ∈ Submodule.span ℂ_[p]
        {ψ : (A a).subgroupOf V → ℂ_[p] | isContinuousHomToCp p _ ψ ∧ ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ ∀ σ : H0,
          (σ : padicInertiaSubgroup p) ∈ H → ∀ d d' : (A a).subgroupOf V,
          (((d' : V) : F) : E) = c a σ * ((d : V) : F) * (c a σ)⁻¹ →
          ψ d' = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ d})
    (hl : ∀ l : V → ℤ_[p], IsHom p ⊤ l → (∀ a, ∀ d : V, (d : F) ∈ A a → l d = 0) → ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      ∀ z u : V, (u : F) = (z : F)⁻¹ * ρ σ z → l u = 0)
    (hy : ∀ j, ∃ a, ∃ v : V, (v : F) * y j * (v : F)⁻¹ ∈ A a) (φ : V → ℂ_[p]) (hφ : isContinuousHomToCp p V φ) :
    φ ∈ Submodule.span ℂ_[p] {ψ : V → ℂ_[p] | ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ isCyclotomicEigenHom p ρ V H w ψ} := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  choose f hf using fun a (σ : H) => hc a ⟨σ, h0 σ.2⟩ σ.2
  let ρ1 := restrictedActionHom p V ρ H h0 hK
  have hρ1 : ∀ (σ : H) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h0 σ.2⟩ v := fun _ _ => rfl
  have hcj : ∀ a (σ : H) (d : V), (((f a σ * ρ1 σ d * (f a σ)⁻¹ : V) : F) : E) =
      c a ⟨σ, h0 σ.2⟩ * (d : F) * (c a ⟨σ, h0 σ.2⟩)⁻¹ := fun a σ d => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hf, hρ1, hρ]
    group
  let e := (Finite.equivFin I).symm
  have h := hHT hp H V ρ1 g n α β y _ (fun a => (A (e a)).subgroupOf V) (fun a => f (e a)) hH (proP_subgroup_of_isOpen p hP hV)
    (isAction_restrict_subgroup p ρ1 hρ1 hA) hM hMk (fun a σ τ => ?_) (fun a σ d hd => hn _ _ _ hd _ (hcj _ σ d)) (fun a ψ hψ => ?_)
    (fun l h1 h2 σ z => ?_) (fun j => ?_) (fun u => φ u)
    ⟨hφ.1.comp continuous_subtype_val, fun a b => hφ.2 a b⟩
  · let L := LinearMap.funLeft ℂ_[p] ℂ_[p] fun v : V => (⟨v, trivial⟩ : (⊤ : Subgroup V))
    show L (fun u => φ u) ∈ _
    rw [← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ h
    rintro ψ ⟨w, h1, h2⟩
    exact Submodule.subset_span ⟨w, h1, ⟨h2.1.1.comp (continuous_id.subtype_mk _),
      fun a b => h2.1.2 ⟨a, trivial⟩ ⟨b, trivial⟩⟩, fun σ hσ u _ => h2.2 ⟨σ, hσ⟩ hσ ⟨u, trivial⟩ trivial⟩
  · apply Subtype.ext
    apply Subtype.ext
    have : (⟨((σ * τ : H) : padicInertiaSubgroup p), h0 (σ * τ).2⟩ : H0) = ⟨σ, h0 σ.2⟩ * ⟨τ, h0 τ.2⟩ := rfl
    show ((f (e a) (σ * τ) : F) : E) = ((f (e a) σ * ρ1 σ (f (e a) τ) : V) : F)
    rw [hf, this]
    simp only [Subgroup.coe_mul, hρ1, hρ, hf, map_mul]
    group
  · refine Submodule.span_mono ?_ (hw _ ψ hψ)
    rintro χ ⟨h1, w, h2, h3⟩
    exact ⟨h1, w, h2, fun σ d d' hd => h3 ⟨σ, h0 σ.2⟩ σ.2 d d' (by rw [hd, hcj])⟩
  · have h3 := hl l h1 (fun a d hd => h2 (e.symm a) d (by rw [e.apply_symm_apply]; exact hd)) ⟨σ, h0 σ.2⟩ σ.2 z
      (z⁻¹ * ρ1 σ z) rfl
    have h4 := h1.2 z trivial (z⁻¹ * ρ1 σ z) trivial
    rwa [mul_inv_cancel_left, h3, add_zero] at h4
  · obtain ⟨a, v, hv⟩ := hy j
    exact ⟨e.symm a, v, by rw [e.apply_symm_apply]; exact hv⟩

end
end AbsoluteGrothendieck.NodalDataConverse
