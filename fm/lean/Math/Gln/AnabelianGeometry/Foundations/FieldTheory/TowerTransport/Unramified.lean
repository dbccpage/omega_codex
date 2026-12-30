import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.AlgebraicExtension

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedOffTransport

open B

theorem galoisInertiaSet_eq_one_of_transport {k L E E' : Type} [Field k] [Field L] [Algebra k L] [Field E]
    [Algebra L E] [Field E'] [Algebra L E'] (S : Set (HPlace k L)) (m : L ≃+* L) (h : E ≃+* E')
    (hh : ∀ y : L, h (algebraMap L E y) = algebraMap L E' (m y))
    (hk : ∀ c : k, ∃ c' : k, m (algebraMap k L c) = algebraMap k L c')
    (hS : ∀ V ∈ S, ∃ V' ∈ S, V'.1 = V.1.comap m.symm.toRingHom)
    (hE : ∀ W : ValuationSubring E, W ≠ ⊤ → (∀ c : k, algebraMap L E (algebraMap k L c) ∈ W) →
      ¬ twOverSet k L S E W → galoisInertiaSet L E W = {1}) :
    ∀ W : ValuationSubring E', W ≠ ⊤ → (∀ c : k, algebraMap L E' (algebraMap k L c) ∈ W) →
      ¬ twOverSet k L S E' W → galoisInertiaSet L E' W = {1} := by
  intro W hW hkW hnS
  let W' : ValuationSubring E := W.comap h.toRingHom
  have memW' : ∀ a : E, a ∈ W' ↔ h a ∈ W := fun a => Iff.rfl
  have hW'1 : W' ≠ ⊤ := by
    intro ht
    apply hW
    refine eq_top_iff.2 fun b _ => ?_
    have hb : h.symm b ∈ W' := by rw [ht]; exact ValuationSubring.mem_top _
    rw [memW', h.apply_symm_apply] at hb
    exact hb
  have hk' : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W' := by
    intro c
    obtain ⟨c', hc'⟩ := hk c
    rw [memW', hh, hc']
    exact hkW c'
  have hnS' : ¬ twOverSet k L S E W' := by
    rintro ⟨V, hV, hVe⟩
    obtain ⟨V', hV', hV'e⟩ := hS V hV
    apply hnS
    refine ⟨V', hV', ?_⟩
    rw [hV'e]
    ext x
    have e1 : algebraMap L E' x = h (algebraMap L E (m.symm x)) := by
      rw [hh, m.apply_symm_apply]
    have e2 : m.symm x ∈ V.1 ↔ algebraMap L E (m.symm x) ∈ W' := by
      rw [← hVe]; rfl
    change algebraMap L E' x ∈ W ↔ m.symm x ∈ V.1
    rw [e1, e2]
    rfl
  have hI := hE W' hW'1 hk' hnS'
  ext σ
  rw [Set.mem_singleton_iff]
  constructor
  · intro hσ
    have hσ1 : ∀ a : E', σ a ∈ W ↔ a ∈ W := hσ.1
    have hσ2 : ∀ a : E', a ∈ W → W.valuation (σ a - a) < 1 := hσ.2
    have hc : ∀ y : L, ((h.trans σ.toRingEquiv).trans h.symm) (algebraMap L E y) =
        algebraMap L E y := by
      intro y
      simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
      rw [hh, AlgEquiv.commutes, ← hh, RingEquiv.symm_apply_apply]
    let τ : E ≃ₐ[L] E := AlgEquiv.ofRingEquiv (f := (h.trans σ.toRingEquiv).trans h.symm) hc
    have hτ : ∀ a : E, h (τ a) = σ (h a) := by
      intro a
      change h (h.symm (σ (h a))) = σ (h a)
      exact h.apply_symm_apply _
    have hτm : τ ∈ galoisInertiaSet L E W' := by
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · rw [memW', memW', hτ, hσ1]
      · have hv := hσ2 (h a) ((memW' a).1 ha)
        rw [AlgebraicExtensionOfRingHom.val_lt_one_iff] at hv ⊢
        rw [memW', map_sub, hτ, memW', map_inv₀, map_sub, hτ]
        refine ⟨hv.1, ?_⟩
        rcases hv.2 with h0 | h0
        · left
          apply h.injective
          rw [map_sub, hτ, h0, map_zero]
        · exact Or.inr h0
    rw [hI] at hτm
    have hτ1 : τ = 1 := hτm
    apply AlgEquiv.ext
    intro b
    have := hτ (h.symm b)
    rw [hτ1, AlgEquiv.one_apply, h.apply_symm_apply] at this
    rw [AlgEquiv.one_apply, ← this]
  · rintro rfl
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    rw [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one

end UnramifiedOffTransport
end G
end PadicSections
