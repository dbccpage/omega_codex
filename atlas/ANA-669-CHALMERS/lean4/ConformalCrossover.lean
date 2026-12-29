import GR002.ConformalScaleDescent

/-! A comparison of two matchings of the same finite reports. Scale descent
and track matching use different terms. The calibration is on a separate port. -/

set_option autoImplicit false

namespace Chalmers.ConformalCrossover
open GR002.ConformalScaleDescent

inductive Role where
  | calibration | data
  deriving DecidableEq

abbrev Port := Role × Bool

structure Terms where
  source : Bool
  calibration : Bool

/-- The two track bijections preserve the port roles and the pairing within each track. -/
def matchPort (swap : Bool) (p : Port) : Port := (p.1, xor p.2 swap)

def delivered (t : Terms) (swap : Bool) : Port := matchPort swap (.data, t.source)

def calibratedReport (t : Terms) (swap : Bool) : Bool :=
  (matchPort swap (.calibration, t.calibration)).2

def decode (t : Terms) (report : Bool) : Port :=
  (.data, xor t.source (xor t.calibration report))

/-- In this fibre the two local reports are fixed. Only the matching varies. -/
def localReports : DiffObs Bool Unit where
  delta := fun _ _ => ()
  Zero := fun _ => True
  zero_refl := fun _ => trivial
  zero_symm := fun _ _ _ => trivial
  zero_trans := fun _ _ _ _ _ => trivial

theorem local_reports_collide (t : Terms) :
    ZeroRel localReports false true ∧ delivered t false ≠ delivered t true := by
  refine ⟨trivial, ?_⟩
  rcases t with ⟨s, c⟩
  cases s <;> cases c <;> decide

theorem no_decoder_from_local_reports (t : Terms) :
    ¬ ∃ f : ObsQuotient localReports → Port,
      ∀ swap, f (ObsQuotient.mk localReports swap) = delivered t swap :=
  descend_blocked_of_witness localReports (delivered t)
    (local_reports_collide t).1 (local_reports_collide t).2

theorem calibration_decodes (t : Terms) (swap : Bool) :
    decode t (calibratedReport t swap) = delivered t swap := by
  rcases t with ⟨s, c⟩
  cases s <;> cases c <;> cases swap <;> decide

theorem coherent_relabeling (p : Port) (swap sourceRename targetRename : Bool) :
    matchPort (xor (xor sourceRename swap) targetRename) (matchPort sourceRename p) =
      matchPort targetRename (matchPort swap p) := by
  rcases p with ⟨r, b⟩
  cases r <;> cases b <;> cases swap <;> cases sourceRename <;> cases targetRename <;> decide

#print axioms local_reports_collide
#print axioms no_decoder_from_local_reports
#print axioms calibration_decodes
#print axioms coherent_relabeling

end Chalmers.ConformalCrossover
