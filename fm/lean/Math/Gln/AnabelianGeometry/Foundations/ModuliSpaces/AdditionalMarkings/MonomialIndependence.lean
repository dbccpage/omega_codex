import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.DegreeUnderExtension
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section

theorem linearIndependent_pow_fin_of_transcendental₂ {K F : Type} [Field K] [Field F] [Algebra K F] {x : F} (hx : Transcendental K x) (N : ℕ) :
    LinearIndependent K (fun m : Fin N => x ^ (m : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hp : Polynomial.aeval x (∑ m : Fin N, Polynomial.monomial (m : ℕ) (g m)) = 0 := by
    simp only [map_sum, Polynomial.aeval_monomial]
    rw [← hg]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).symm
  have h0 := (transcendental_iff.1 hx) _ hp
  have h1 := congrArg (fun p => Polynomial.coeff p (i : ℕ)) h0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h1
  rwa [Finset.sum_eq_single i (fun b _ hb => if_neg (fun h => hb (Fin.ext h))) (by simp), if_pos rfl] at h1

theorem transcendental_of_linearIndependent_pow_fin {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    (h : ∀ N, LinearIndependent K (fun m : Fin N => x ^ (m : ℕ))) : Transcendental K x := by
  rw [transcendental_iff]
  intro p hp
  have hl := Fintype.linearIndependent_iff.1 (h (p.natDegree + 1)) (fun m => p.coeff m) (by
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [Fin.sum_univ_eq_sum_range (fun m => p.coeff m • x ^ m)]
    exact hp)
  ext m
  rw [Polynomial.coeff_zero]
  by_cases hm : m < p.natDegree + 1
  · exact hl ⟨m, hm⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem linearIndependent_pow_mul_pow {K F : Type} [Field K] [Field F] [Algebra K F] {x z : F} (hx : Transcendental K x) {e : ℕ}
    (he : (minpoly (IntermediateField.adjoin K {x}) z).natDegree = e) (N : ℕ) :
    LinearIndependent K (fun q : Fin N × Fin e => x ^ (q.1 : ℕ) * z ^ (q.2 : ℕ)) := by
  subst he
  let x0 : IntermediateField.adjoin K {x} := ⟨x, IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
  have hb : LinearIndependent K (fun m : Fin N => x0 ^ (m : ℕ)) := by
    apply LinearIndependent.of_comp (IntermediateField.val (IntermediateField.adjoin K {x})).toLinearMap
    have hf : (⇑(IntermediateField.val (IntermediateField.adjoin K {x})).toLinearMap ∘ fun m : Fin N => x0 ^ (m : ℕ)) =
        fun m : Fin N => x ^ (m : ℕ) := by
      ext m
      simp [x0]
    rw [hf]
    exact linearIndependent_pow_fin_of_transcendental₂ hx N
  have hc := linearIndependent_pow (K := IntermediateField.adjoin K {x}) z
  have := linearIndependent_smul hb hc
  convert this using 1
  skip

end
end AdditionalMarkingTuples
end G
end PadicSections
