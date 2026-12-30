import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
open MvPolynomial

theorem derivation_aeval_eq_sum_pderiv₃ {k F : Type} [Field k] [Field F] [Algebra k F] (δ : Derivation k F F)
    (x : Fin 2 → F) (P : MvPolynomial (Fin 2) k) :
    δ (aeval x P) = ∑ i, aeval x (pderiv i P) * δ (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P n hP =>
    rw [map_mul, Derivation.leibniz, hP, smul_eq_mul, smul_eq_mul, aeval_X]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Fin.sum_univ_two]
    fin_cases n <;> simp [pderiv_X] <;> ring

theorem aeval_mem_intermediateField₆ {k F : Type} [Field k] [Field F] [Algebra k F] (K : IntermediateField k F)
    (x : Fin 2 → F) (hx : ∀ i, x i ∈ K) (P : MvPolynomial (Fin 2) k) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [K.algebraMap_mem a]
  | add P Q hP hQ => rw [map_add]; exact K.add_mem hP hQ
  | mul_X P n hP => rw [map_mul, aeval_X]; exact K.mul_mem hP (hx n)

theorem totalDegree_pderiv_lt₂ {k : Type} [Field k] (P : MvPolynomial (Fin 2) k) (i : Fin 2)
    (h : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv i P).support
    (support_nonempty.2 h) fun s => s.sum fun _ e => e
  have h1 : (pderiv i P).totalDegree = m.sum fun _ e => e := hmax
  have hc : coeff (m + Finsupp.single i 1) P ≠ 0 := by
    intro h0
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, CompatibilityTheory.MvPolynomial.coeff_pderiv, h0, zero_mul] at hm
    exact hm rfl
  have h2 := le_totalDegree (CompatibilityTheory.MvPolynomial.mem_support_iff.2 hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

end G
end PadicSections
