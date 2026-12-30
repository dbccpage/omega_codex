import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ImperfectionDegree.Part01
noncomputable section
open Classical Polynomial
namespace PadicSections.G.MvA3
namespace RankUpperBound
open ImperfectionDegreePart01

variable {E : Type} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]

theorem rk_le (K : Subfield E) (b : E) (hbK : b ∈ K)
    (hb : ∀ a ∈ K, a ∈ IntermediateField.adjoin (Kp p K) ({b} : Set E)) [FiniteDimensional K E] :
    Module.finrank (Pw (E := E) p) E ≤ p := by
  set Q := Kp p K
  have hbp : b ^ p ∈ Q := ⟨⟨b, hbK⟩, by simp [frobenius_def]⟩
  obtain ⟨hm, hfm⟩ := rk_small p Q b hbp
  let P' : IntermediateField Q E := (Pw (E := E) p).toIntermediateField (fun x => imperfectionDegree_lemma1 p K x.2)
  let K' : IntermediateField Q E := K.toIntermediateField (fun x => kp_le p K x.2)
  have hK' : K' = IntermediateField.adjoin Q ({b} : Set E) := by
    apply le_antisymm
    · intro a ha; exact hb a ha
    · rw [IntermediateField.adjoin_le_iff]; intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hbK
  have e1 : Module.finrank Q P' = Module.finrank K E := by
    symm
    refine Algebra.finrank_eq_of_equiv_equiv ((frobenius E p).comp K.subtype).rangeRestrictFieldEquiv
      ((frobenius E p).rangeRestrictFieldEquiv) ?_
    ext y; rfl
  have e2 := Module.finrank_mul_finrank Q P' E
  have e3 := Module.finrank_mul_finrank Q K' E
  have e4 : Module.finrank K' E = Module.finrank K E := rfl
  have e5 : Module.finrank P' E = Module.finrank (Pw (E := E) p) E := rfl
  have hm' : Module.finrank Q K' ≤ p := by rw [hK']; exact hm
  have hn : 0 < Module.finrank K E := Module.finrank_pos
  rw [e1, ← e3, e4, e5] at e2
  have : Module.finrank K E * Module.finrank (Pw (E := E) p) E ≤ Module.finrank K E * p := by
    rw [e2, mul_comm]; exact Nat.mul_le_mul_left _ hm'
  exact Nat.le_of_mul_le_mul_left this hn

end RankUpperBound
end PadicSections.G.MvA3
