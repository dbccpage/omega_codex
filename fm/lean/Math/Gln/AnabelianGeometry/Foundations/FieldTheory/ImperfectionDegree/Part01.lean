import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.MvA3
namespace ImperfectionDegreePart01

variable {E : Type} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]

theorem rk_small (Kp : Subfield E) (b : E) (hbp : b ^ p ∈ Kp) :
    Module.finrank Kp (IntermediateField.adjoin Kp ({b} : Set E)) ≤ p ∧
    FiniteDimensional Kp (IntermediateField.adjoin Kp ({b} : Set E)) := by
  let q : Kp[X] := X ^ p - C ⟨b ^ p, hbp⟩
  have hq0 : q ≠ 0 := X_pow_sub_C_ne_zero hp.out.pos _
  have hqb : aeval b q = 0 := by
    simp only [q, map_sub, map_pow, aeval_X, aeval_C]; exact sub_eq_zero.mpr rfl
  have hint : IsIntegral Kp b := ⟨q, (monic_X_pow_sub_C _ hp.out.ne_zero), by simpa [aeval_def] using hqb⟩
  refine ⟨?_, IntermediateField.adjoin.finiteDimensional hint⟩
  rw [IntermediateField.adjoin.finrank hint]
  calc (minpoly Kp b).natDegree ≤ q.natDegree :=
        natDegree_le_of_dvd (minpoly.dvd Kp b hqb) hq0
    _ = p := natDegree_X_pow_sub_C

abbrev Kp (K : Subfield E) : Subfield E := ((frobenius E p).comp K.subtype).fieldRange

abbrev Pw : Subfield E := (frobenius E p).fieldRange

theorem kp_le (K : Subfield E) : Kp p K ≤ K := by
  rintro _ ⟨y, rfl⟩
  simpa [frobenius_def] using pow_mem y.2 p

theorem imperfectionDegree_lemma1 (K : Subfield E) : Kp p K ≤ Pw p := by
  rintro _ ⟨y, rfl⟩
  exact ⟨y, rfl⟩

end ImperfectionDegreePart01
end PadicSections.G.MvA3
