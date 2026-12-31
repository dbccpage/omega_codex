import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def S5Esymm : Prop := ∀ (m : ℕ) (s t : Multiset ℂ), s.card = m → t.card = m →
  (∀ k ∈ Finset.Icc 1 m, s.esymm k = t.esymm k) → s = t

end ArtinAllFieldsProofs.EfAuto
