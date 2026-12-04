import Nc.Tow.Relay
import Nc.G.Contract

namespace ComputationReview.ChannelAgreement.External

/-- Use the three original relay tables. Only the words seen by the middle role change. -/
def relayWeight (F : Type) [CommRing F] (code : Bool → Bool) (x y u v : Bool) : F :=
  Nc.Tow.relTab F 0 (fun _ => x) (fun _ _ => u) *
  Nc.Tow.relTab F 1 (fun _ => false) (fun edge _ => if edge.val then code v else code u) *
  Nc.Tow.relTab F 2 (fun _ => y) (fun _ _ => v)

theorem coded_relay (F : Type) [CommRing F] (code : Bool → Bool) (x y : Bool) :
    ∑ u : Bool, ∑ v : Bool, relayWeight F code x y u v =
      (if code x = code y then (1 : F) else 0) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases hf : code false <;> cases ht : code true <;> cases x <;> cases y <;>
    simp [relayWeight, Nc.Tow.relTab, h20, h21, hf, ht]

theorem blind_relay_accepts_unequal :
    ∑ u : Bool, ∑ v : Bool, relayWeight Int (fun _ => false) false true u v = 1 :=
  coded_relay Int (fun _ => false) false true

end ComputationReview.ChannelAgreement.External

#print axioms ComputationReview.ChannelAgreement.External.coded_relay
#print axioms ComputationReview.ChannelAgreement.External.blind_relay_accepts_unequal
#print axioms Nc.G.contract
#print axioms Nc.Tow.relay
