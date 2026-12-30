import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitInduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem detEqZeta_of_parts (hO : AddOrbitPreservesAdmissible) (hZO : ZetaAddOrbit)
    (hZT : ZetaTrivialOfNoFixedPlace) (hDO : DeterminantAddOrbit) (hT : DeterminantTrivialOfNoFixedPlace) : DualTraceFormula := by
  intro k F _ _ _ _ p a hp hch ha hF s hs hfix C hC hCn hCs D S hS1 hS0 hSD hSs hDs hdeg H hH hHs
    _ A hA
  have hset : DualTraceFormulaSetting k F p a s C := ⟨hp, hch, ha, hF, hs, hfix, hC, hCn, hCs⟩
  have hadm : CartierTraceAdmissible p a s S D H := ⟨hS1, hS0, hSD, hSs, hDs, hH, hHs⟩
  have hdet : grdDet2 C D (grdFr s (p ^ a) H) = ((LinearMap.charpoly A).reverse : PowerSeries k) := by
    have hex : FiniteDimensional k (DualCohomologyQuotient k C D) ∧ ∃ A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D,
        ∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f) :=
      ⟨inferInstance, A, hA⟩
    unfold grdDet2
    rw [dif_pos hex]
    have hAe : hex.2.choose = A := by
      apply LinearMap.ext
      intro ξ
      induction ξ using Submodule.Quotient.induction_on with
      | _ f => rw [hex.2.choose_spec f, hA f]; rfl
    rw [hAe]
  rw [← hdet]
  ext m
  have h := trunc_det_eq_trunc_zeta_key hO hZO hZT hDO hT k F p a s C hset H m _ S D hadm hdeg rfl
  have h2 := congrArg (fun q : Polynomial k => q.coeff m) h
  simpa [PowerSeries.coeff_trunc] using h2

end G
end PadicSections
