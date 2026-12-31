import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.TwoBlocksStatement

namespace PadicSections
namespace G

theorem e1SumOf_holds : PadicSections.G.E1SumOf := by
  intro hC k K _ _ _ htr J hJ
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let φ : MvPolynomial (Fin 3 ⊕ Fin 3) K ≃+* MvPolynomial (Fin 6) K :=
    (MvPolynomial.renameEquiv K e).toRingEquiv
  obtain ⟨q', hq'0, hq'⟩ := hC k K htr 6 (J.map φ) (by
    intro P hP hPr hle
    have hP' : (P.comap φ).IsPrime := Ideal.comap_isPrime _ _
    have hPr' : Submodule.IsPrincipal (P.comap φ) := by
      obtain ⟨p, hp⟩ := hPr
      refine ⟨⟨φ.symm p, ?_⟩⟩
      rw [← Ideal.map_symm, hp]
      change Ideal.map φ.symm (Ideal.span {p}) = Ideal.span {φ.symm p}
      rw [Ideal.map_span, Set.image_singleton]
    exact hJ _ hP' hPr' (Ideal.map_le_iff_le_comap.mp hle))
  refine ⟨MvPolynomial.rename e.symm q', ?_, ?_⟩
  · intro h
    apply hq'0
    have hinj := MvPolynomial.rename_injective (R := k) _ e.symm.injective
    exact hinj (by rw [h, map_zero])
  · rw [MvPolynomial.map_rename]
    have h1 : MvPolynomial.rename e.symm (MvPolynomial.map (algebraMap k K) q') =
        φ.symm (MvPolynomial.map (algebraMap k K) q') := rfl
    rw [h1]
    have h2 : Ideal.map φ J = Ideal.comap φ.symm J := Ideal.map_comap_of_equiv φ
    rw [h2] at hq'
    exact hq'

end G
end PadicSections
