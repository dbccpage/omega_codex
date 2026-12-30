import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Galois

theorem conjugation (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] : Conjugation p n :=
  fun σ _ _ ⟨_, _, H⟩ =>
    let ⟨_, _, h⟩ := exists_isConjugate σ H.mem
    ⟨_, _, h.hasPeriod H⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel
