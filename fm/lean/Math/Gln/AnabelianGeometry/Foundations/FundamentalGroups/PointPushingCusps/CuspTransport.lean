import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushingCusps.LiftingStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem cusp_moves_of_keeps_function_field (hK : LiftPreservesFunctionField) : LiftMovesCusps := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hl0 S hS io hio si h τ hL hL' hSS
    hτio hτA W hW
  obtain ⟨hF, -⟩ := hK k L A F AA l hB hAA hAlg hl hl0 S hS io hio si h τ hL hL' hτio hτA
  have hτA' : ∀ b : A, τ.symm (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap A F b)) =
      algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap A F (si.symm b)) := by
    intro b
    rw [RingEquiv.symm_apply_eq, hτA, RingEquiv.apply_symm_apply]
  have hτio' : ∀ y, τ.symm (io y) = io (h.symm y) := by
    intro y
    rw [RingEquiv.symm_apply_eq, hτio, RingEquiv.apply_symm_apply]
  obtain ⟨V, ⟨V0, hV0S, hVV0⟩, hWV⟩ := hW
  have hWmem : ∀ f : F, algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) f ∈ W.1 ↔ f ∈ V.1 := by
    intro f
    rw [← hWV]
    rfl
  let W'r : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := W.1.comap τ.symm.toRingHom
  have hW'r : ∀ m, m ∈ W'r ↔ τ.symm m ∈ W.1 := fun m => Iff.rfl
  have hW'A : ∀ c : A, algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap A F c) ∈ W'r := by
    intro c
    rw [hW'r, hτA', hWmem]
    exact V.2.1 _
  have hW'top : W'r ≠ ⊤ := by
    intro htop
    apply W.2.1
    refine eq_top_iff.mpr (fun m _ => ?_)
    have : τ m ∈ W'r := htop ▸ ValuationSubring.mem_top _
    rw [hW'r, RingEquiv.symm_apply_apply] at this
    exact this
  let W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S) := ⟨W'r, hW'top, hW'A⟩
  let V'r : ValuationSubring F := W'r.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)))
  have hV'r : ∀ f, f ∈ V'r ↔ algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) f ∈ W'r := fun f => Iff.rfl
  have hV'A : ∀ c : A, algebraMap A F c ∈ V'r := fun c => (hV'r _).2 (hW'A c)
  have hV'top : V'r ≠ ⊤ := by
    intro htop
    obtain ⟨f0, hf0⟩ : ∃ f0 : F, f0 ∉ V.1 := by
      by_contra hc
      push Not at hc
      exact V.2.2 (eq_top_iff.mpr (fun f _ => hc f))
    obtain ⟨f1, hf1⟩ := hF f0
    have hmem : f1 ∈ V'r := htop ▸ ValuationSubring.mem_top _
    rw [hV'r, hW'r, ← hf1, RingEquiv.symm_apply_apply, hWmem] at hmem
    exact hf0 hmem
  let V' : HPlace A F := ⟨V'r, hV'A, hV'top⟩
  let V0'r : ValuationSubring L := V'r.comap (algebraMap L F)
  have hkey : ∀ a a' : L, h (algebraMap L _ a) = algebraMap L _ a' →
      (a ∈ V0.1 ↔ a' ∈ V0'r) := by
    intro a a' haa
    change a ∈ V0.1 ↔ algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a') ∈ W'r
    rw [hW'r, ← hio, hτio', ← haa, RingEquiv.symm_apply_apply, hio, hWmem, ← hVV0]
    rfl
  have hV0'k : ∀ c : k, algebraMap k L c ∈ V0'r := by
    intro c
    change algebraMap L F (algebraMap k L c) ∈ V'r
    rw [← hB.2.2.2.2.1 c]
    exact hV'A _
  have hV0'top : V0'r ≠ ⊤ := by
    intro htop
    obtain ⟨a0, ha0⟩ : ∃ a0 : L, a0 ∉ V0.1 := by
      by_contra hc
      push Not at hc
      exact V0.2.2 (eq_top_iff.mpr (fun f _ => hc f))
    obtain ⟨a1, ha1⟩ := hL a0
    exact ha0 ((hkey a0 a1 ha1).2 (htop ▸ ValuationSubring.mem_top _))
  let V0' : HPlace k L := ⟨V0'r, hV0'k, hV0'top⟩
  have hV0'S : V0' ∈ S := hSS V0 hV0S V0' hkey
  refine ⟨W', ⟨V', ⟨V0', hV0'S, rfl⟩, rfl⟩, ?_⟩
  intro σ σ' hσ
  constructor
  · intro hs x
    change τ.symm (σ' x) ∈ W.1 ↔ τ.symm x ∈ W.1
    rw [hσ x, RingEquiv.symm_apply_apply]
    exact hs _
  · intro hs a
    have := hs (τ a)
    change τ.symm (σ' (τ a)) ∈ W.1 ↔ τ.symm (τ a) ∈ W.1 at this
    rwa [hσ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this

end G
end PadicSections
