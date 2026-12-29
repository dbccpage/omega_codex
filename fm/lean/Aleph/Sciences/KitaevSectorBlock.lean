/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/FermionSign/KitaevSectorBlock.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
import Std
namespace KitaevSectorBlock
abbrev State := Bool → Bool → Int
def sign (g : Bool) : Int := if g then -1 else 1
def flux (v : State) : State := fun g b => sign g * v g b
def hopping (v : State) : State := fun g b => sign g * v g (!b)
def project (sector : Bool) (v : State) : State := fun g b => if g = sector then v g b else 0

theorem flux_involution (v : State) : flux (flux v) = v := by
  funext g b; cases g <;> simp [flux, sign]

theorem hopping_involution (v : State) : hopping (hopping v) = v := by
  funext g b; cases g <;> cases b <;> simp [hopping, sign]

theorem flux_commutes_hopping (v : State) : flux (hopping v) = hopping (flux v) := by
  rfl

theorem project_commutes_hopping (sector : Bool) (v : State) :
    project sector (hopping v) = hopping (project sector v) := by
  funext g b; cases sector <;> cases g <;> simp [project, hopping, sign]

theorem sector_decomposition (v : State) (g b : Bool) :
    project false v g b + project true v g b = v g b := by
  cases g <;> simp [project]

theorem restricted_hopping (v : State) (g b : Bool) :
    hopping v g b = sign g * v g (!b) := rfl

theorem sectors_distinct : sign false ≠ sign true := by decide
end KitaevSectorBlock
#print axioms KitaevSectorBlock.flux_involution
#print axioms KitaevSectorBlock.hopping_involution
#print axioms KitaevSectorBlock.flux_commutes_hopping
#print axioms KitaevSectorBlock.project_commutes_hopping
#print axioms KitaevSectorBlock.sector_decomposition
#print axioms KitaevSectorBlock.restricted_hopping
#print axioms KitaevSectorBlock.sectors_distinct
