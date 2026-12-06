import Paper

namespace Eschaton.History

def count (h : Bool × Bool) : Nat := h.1.toNat + h.2.toNat

/-- Either order records one mark. Its first position cannot be read from that count. -/
theorem first_lost : ¬ ∃ f : Nat → Bool, ∀ h : Bool × Bool, f (count h) = h.1 :=
  PreMssn.collapsed_observation_barrier count Prod.fst (true, false) (false, true)
    rfl (by decide)

/-- Doubling the number of marks is a well-defined question on realized reports. -/
theorem doubled_descends :
    ∃ f : PreMssn.ReportImage count → Nat, ∀ h, f ⟨count h, ⟨h, rfl⟩⟩ = 2 * count h :=
  (PreMssn.history_report_criterion count (fun h => 2 * count h)).mpr
    (fun _ _ eq => congrArg (2 * ·) eq)

#print axioms first_lost
#print axioms doubled_descends
end Eschaton.History
