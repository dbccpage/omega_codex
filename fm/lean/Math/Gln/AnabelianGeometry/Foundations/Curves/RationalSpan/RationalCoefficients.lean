import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Statement
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.CoefficientInduction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem expansionCoefficientsRational_holds : ExpansionCoefficientsRational := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 L V t f j hV ht hu hf
  unfold Cv.cf
  split
  · rename_i h
    obtain ⟨M, hz, hE⟩ := Classical.choose_spec h
    set a := Classical.choose h
    have key : ∀ n : ℕ, ∀ i, M - n < i → a i ∈ L := by
      intro n
      induction n with
      | zero => intro i hi; rw [hz i (by omega)]; exact L.zero_mem
      | succ n ih =>
        intro i hi
        push_cast at hi
        by_cases h1 : M - n < i
        · exact ih i h1
        · exact C.expansion_coeff_mem_of_higher_coeff_mem L V t f a M hV ht hu hf hz hE i (fun i' hi' => ih i' (by omega))
    exact key (M - j + 1).toNat j (by omega)
  · exact L.zero_mem

end PadicSections.G.ThetaVarieties
