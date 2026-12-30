import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.Limit
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.NondegenerateZeroAlgebraic

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

theorem multivariateHensel_holds : MultivariateHenselLemma := by
  intro E _ O hS n P a hres hunit
  obtain ⟨hdet, hcase⟩ := exists_newton_seq_jacobian_det O P a hres hunit
  rcases hcase with h0 | ⟨π, hπ0, hπm, c, hca, hcP, hcm, hcd⟩
  · exact ⟨a, h0, fun i => rfl⟩
  obtain ⟨L, _, _, ℓ, hz, hd, hcl⟩ :=
    exists_extension_zero_newton_limit O hS P a hdet π hπm c hca hcP hcm hcd hπ0
  have : IsAlgClosed E := hS.1
  have hb := mem_range_of_jacobian_det_ne_zero (K := E) (L := L) (fun i => map O.subtype (P i)) ℓ hz hd
  choose b hb using hb
  have hbO : ∀ j, b j ∈ O := by
    intro j
    have h1 := hcl j (b j) (hb j)
    apply O.mem_of_valuation_le_one
    have e : b j = (b j - a j) + a j := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h1.le (O.valuation_le_one _))
  let b' : Fin n → O := fun j => ⟨b j, hbO j⟩
  refine ⟨b', fun i => ?_, fun j => ?_⟩
  · have h1 := hensel_aeval_map_subtype_eq_key (L := L) O b' (P i)
    have e : (fun j => algebraMap E L (b' j : E)) = ℓ := funext hb
    rw [e, hz i] at h1
    have h2 : ((eval b' (P i) : O) : E) = 0 :=
      (algebraMap E L).injective (by rw [← h1, map_zero])
    exact Subtype.ext h2
  · apply Ideal.Quotient.eq.mpr
    rw [O.valuation_lt_one_iff]
    have := hcl j (b j) (hb j)
    simpa [b'] using this

end G
end PadicSections
