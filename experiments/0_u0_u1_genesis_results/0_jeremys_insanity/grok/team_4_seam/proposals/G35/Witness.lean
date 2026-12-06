/-!
G35. An authority packet stored as five fields.
Possession of that record does not set a standing bit.
-/

set_option autoImplicit false

namespace GrokCosmos

structure G35Packet where
  report : Bool
  jurisdiction : Bool
  permission : Bool
  procedure : Bool
  appeal : Bool

/-- The five fields are the packet. Standing is a separate bit. -/
structure G35Held where
  packet : G35Packet
  standing : Bool

def g35Packet : G35Packet where
  report := true
  jurisdiction := true
  permission := true
  procedure := true
  appeal := true

def g35HeldWithoutStanding : G35Held where
  packet := g35Packet
  standing := false

def g35HeldWithStanding : G35Held where
  packet := g35Packet
  standing := true

theorem g35_same_five_fields :
    g35HeldWithoutStanding.packet.report = g35HeldWithStanding.packet.report ∧
    g35HeldWithoutStanding.packet.jurisdiction = g35HeldWithStanding.packet.jurisdiction ∧
    g35HeldWithoutStanding.packet.permission = g35HeldWithStanding.packet.permission ∧
    g35HeldWithoutStanding.packet.procedure = g35HeldWithStanding.packet.procedure ∧
    g35HeldWithoutStanding.packet.appeal = g35HeldWithStanding.packet.appeal ∧
    g35HeldWithoutStanding.packet.report = true ∧
    g35HeldWithoutStanding.packet.jurisdiction = true ∧
    g35HeldWithoutStanding.packet.permission = true ∧
    g35HeldWithoutStanding.packet.procedure = true ∧
    g35HeldWithoutStanding.packet.appeal = true ∧
    g35HeldWithoutStanding.standing = false ∧
    g35HeldWithStanding.standing = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem g35_five_fields_do_not_imply_standing :
    ¬ ∃ f : G35Packet → Bool,
      f g35HeldWithoutStanding.packet = g35HeldWithoutStanding.standing ∧
      f g35HeldWithStanding.packet = g35HeldWithStanding.standing := by
  intro h
  rcases h with ⟨f, hf0, hf1⟩
  have contra : false = true := hf0.symm.trans hf1
  cases contra

end GrokCosmos
