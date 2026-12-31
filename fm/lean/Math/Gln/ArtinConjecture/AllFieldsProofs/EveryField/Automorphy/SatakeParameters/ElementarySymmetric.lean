import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.ElementarySymmetricStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto

theorem s5Esymm_holds : S5Esymm := by
  intro m s t hs ht h
  have hp : (s.map fun a => Polynomial.X - Polynomial.C a).prod
      = (t.map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hs, ht]
    apply Finset.sum_congr rfl
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [Multiset.esymm]
    · rw [h j (Finset.mem_Icc.mpr ⟨hpos, by simp at hj; omega⟩)]
  have := congrArg Polynomial.roots hp
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using this

end ArtinAllFieldsProofs.EfAuto
