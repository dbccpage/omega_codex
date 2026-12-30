import WitnessedDifference.CochainTransport
import WitnessedDifference.PrefixEndpointAdmissibility
import LggrVII
import Aleph.«1.1.0.0.201.LggrVIII»

namespace LggrTransportRecovery
open WitnessedDifference

/- Exact-image repair is the right-projection instance of DER-38's Repairs.
   This adds no additive-group assumptions to the source's arbitrary types. -/
theorem recover_retraction
    {C0_S C1_S C0_T C1_T : Type}
    (Ds : C0_S → C1_S) (Dt : C0_T → C1_T)
    (F1 : C1_S → C1_T) (G0 : C0_T → C0_S) (G1 : C1_T → C1_S)
    (square : ∀ y, G1 (Dt y) = Ds (G0 y))
    (retract : ∀ h, G1 (F1 h) = h) (h : C1_S) :
    ((∃ y, Dt y = F1 h) → (∃ x, Ds x = h)) ∧
    ((∀ x, Ds x ≠ h) → (∀ y, Dt y ≠ F1 h)) := by
  have reflect : (∃ y, Dt y = F1 h) → (∃ x, Ds x = h) := by
    intro ⟨y, hy⟩
    have repair : CochainTransport.Repairs (fun _ b => b) Dt (F1 h) (F1 h) :=
      ⟨y, hy.symm⟩
    obtain ⟨x, hx⟩ := CochainTransport.retraction_reflects_repair
      (fun _ b => b) (fun _ b => b) Ds Dt F1 G0 G1
      (fun _ _ => rfl) square retract (x := h) (y := h) repair
    exact ⟨x, hx.symm⟩
  exact ⟨reflect, fun bad y hy => by
    obtain ⟨x, hx⟩ := reflect ⟨y, hy⟩
    exact bad x hx⟩

/- The generic collision lemma is reused, not rediscovered. The chord instance
   is already a canonical DER-208 result. Both source conjuncts are retained. -/
theorem recover_noninjective :
    (∀ {α β : Type} (F1 : α → β) (ha hb : α),
      ha ≠ hb → F1 ha = F1 hb → ¬ (∃ G1 : β → α, ∀ h : α, G1 (F1 h) = h)) ∧
    ¬ (∃ G1 : (Int × Int) → (Int × Int × Int),
      ∀ h : Int × Int × Int, G1 (LggrVIII.lossyChordDrop h.1 h.2.1 h.2.2) = h) := by
  exact ⟨LggrVIII.non_injective_projection_blocks_retraction.1,
    PrefixEndpointAdmissibility.chord_drop_no_left_inverse⟩

theorem recover_streaming :
    (LggrVIII.cycleD1 1 1 1 ≠ 0 ∧
      LggrVIII.openChainD0 0 1 2 = LggrVIII.lossyChordDrop 1 1 1) ∧
    (∀ {α β γ δ : Type} (Ds : δ → α) (Dt : γ → β)
      (F1 : α → β) (G1 : β → α) (G0 : γ → δ),
      (∀ h, G1 (F1 h) = h) → (∀ y, G1 (Dt y) = Ds (G0 y)) →
      ∀ h, (∃ y, Dt y = F1 h) → (∃ x, Ds x = h)) := by
  refine ⟨⟨by decide, rfl⟩, ?_⟩
  intro α β γ δ Ds Dt F1 G1 G0 retract square h
  exact (recover_retraction Ds Dt F1 G0 G1 square retract h).1

theorem recover_exactness_collision :
    ¬ (∃ x0 x1 x2 : Int, LggrVII.triangleD0 x0 x1 x2 = (1,1,1)) ∧
    (∃ x0 x1 x2 : Int, LggrVII.triangleD0 x0 x1 x2 = (1,1,2)) ∧
    LggrVIII.lossyChordDrop 1 1 1 = LggrVIII.lossyChordDrop 1 1 2 ∧
    LggrVIII.openChainD0 0 1 2 = LggrVIII.lossyChordDrop 1 1 1 := by
  have masks := PrefixEndpointAdmissibility.chord_drop_masks
  refine ⟨?_, ⟨0,1,2,rfl⟩, rfl, rfl⟩
  intro ⟨x0,x1,x2,h⟩
  apply masks.1
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun a : Int × Int × Int => a.2.1) h
  have h2 := congrArg (fun a : Int × Int × Int => a.2.2) h
  exact ⟨x0,x1,x2,h0,h1,h2⟩

/- Noninjectivity alone does not imply failure to reflect exactness. If both
   coboundaries are identity, every cochain is exact even for a constant map. -/
theorem noninjective_can_reflect :
    (¬ ∃ G : Unit → Bool, ∀ h, G () = h) ∧
    (∀ h : Bool, (∃ y : Unit, y = ()) → ∃ x : Bool, x = h) := by
  refine ⟨?_, fun h _ => ⟨h,rfl⟩⟩
  exact recover_noninjective.1 (fun _ : Bool => ()) false true (by decide) rfl

end LggrTransportRecovery

#print axioms LggrTransportRecovery.recover_retraction
#print axioms LggrTransportRecovery.recover_noninjective
#print axioms LggrTransportRecovery.recover_streaming
#print axioms LggrTransportRecovery.recover_exactness_collision
#print axioms LggrTransportRecovery.noninjective_can_reflect
