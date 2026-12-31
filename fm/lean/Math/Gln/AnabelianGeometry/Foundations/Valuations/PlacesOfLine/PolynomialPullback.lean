import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialPullbackValues

open HE LineArithmeticStep ConstantsPolynomialPullback Polynomial

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

omit [Fact p.Prime] in
theorem exists_eval_div_eval_mem_Omm (hOm : OmAx l D) {m : ℕ} {t : D.Om} (ht : t ∈ D.Omm m) (P Q : Polynomial D.Om) :
    ∃ m', m ≤ m' ∧ P.eval t / Q.eval t ∈ D.Omm m' := by
  classical
  choose mf hmf using hOm.2.2.1
  set m' := m + (∑ i ∈ P.support, mf (P.coeff i)) + ∑ i ∈ Q.support, mf (Q.coeff i)
  have hmono := hOm.2.1
  have hP : ∀ n, P.coeff n ∈ D.Omm m' := by
    intro n
    by_cases hn : n ∈ P.support
    · exact hmono (show mf (P.coeff n) ≤ m' by
        have := Finset.single_le_sum (f := fun i => mf (P.coeff i)) (fun _ _ => Nat.zero_le _) hn
        omega) (hmf _)
    · rw [notMem_support_iff.1 hn]; exact (D.Omm m').zero_mem
  have hQ : ∀ n, Q.coeff n ∈ D.Omm m' := by
    intro n
    by_cases hn : n ∈ Q.support
    · exact hmono (show mf (Q.coeff n) ≤ m' by
        have := Finset.single_le_sum (f := fun i => mf (Q.coeff i)) (fun _ _ => Nat.zero_le _) hn
        omega) (hmf _)
    · rw [notMem_support_iff.1 hn]; exact (D.Omm m').zero_mem
  have ht' : t ∈ D.Omm m' := hmono (show m ≤ m' by omega) ht
  have hev : ∀ R : Polynomial D.Om, (∀ n, R.coeff n ∈ D.Omm m') → R.eval t ∈ D.Omm m' := by
    intro R hR
    rw [eval_eq_sum_range]
    exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hR i) (Subfield.pow_mem _ ht' i)
  exact ⟨m', by omega, Subfield.div_mem _ (hev P hP) (hev Q hQ)⟩

variable [CharP D.Om p]

theorem pull {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) {g : Polynomial (RatFuncZModClosure p)}
    (hg : ∀ n, g.coeff n ∈ constantFieldImage p D he) : ∃ G : Polynomial (kO p D), G.map (phi p D he) = g := by
  have : g ∈ Polynomial.lifts (phi p D he) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨x, hx⟩ := hg n
    exact ⟨x, hx⟩
  obtain ⟨G, hG⟩ := this
  exact ⟨G, hG⟩

end PolynomialPullbackValues
end G
end PadicSections
