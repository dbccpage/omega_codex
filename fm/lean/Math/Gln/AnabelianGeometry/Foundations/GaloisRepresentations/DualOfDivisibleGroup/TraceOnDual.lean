import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Lattice

noncomputable section

namespace PadicSections
namespace G

theorem exists_matrix_of_pi_padicQuotientInt_end (hE : PruferEndEqSmul) (l : ℕ) [Fact l.Prime] {r : ℕ}
    (B' : (Fin r → PadicQuotientInt l) →+ (Fin r → PadicQuotientInt l)) :
    ∃ β : Matrix (Fin r) (Fin r) ℤ_[l], ∀ y i, B' y i = ∑ j, β i j • y j := by
  choose β hβ using fun i j =>
    hE l ((Pi.evalAddMonoidHom _ i).comp (B'.comp (AddMonoidHom.single (fun _ : Fin r => PadicQuotientInt l) j)))
  refine ⟨β, fun y i => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact hβ i j (y j)

theorem trace_pruferDualPrecomp_eq_matrix_trace (hE : PruferEndEqSmul) (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J]
    {r : ℕ} (E : J ≃+ (Fin r → PadicQuotientInt l)) (B : J →+ J) (β : Matrix (Fin r) (Fin r) ℤ_[l])
    (hβ : ∀ x i, E (B x) i = ∑ j, β i j • E x j) :
    LinearMap.trace ℤ_[l] (J →+ PadicQuotientInt l) (PruferDualPrecomp l B) = Matrix.trace β := by
  let Ψ := LinearEquiv.ofBijective (pruferDualLatticeCoords l E) (pruferDualLatticeCoords_bij l E hE)
  have hconj : PruferDualPrecomp l B = Ψ.conj (Matrix.toLin' β.transpose) := by
    apply LinearMap.ext
    intro φ
    obtain ⟨v, rfl⟩ := Ψ.surjective φ
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    ext x
    show pruferDualLatticeCoords l E v (B x) = pruferDualLatticeCoords l E (Matrix.toLin' β.transpose v) x
    rw [pruferDualLatticeCoords_apply, pruferDualLatticeCoords_apply]
    simp only [hβ, Finset.smul_sum, smul_smul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [mul_comm]
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℤ_[l] (Pi.basisFun ℤ_[l] (Fin r)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', Matrix.trace_transpose]

end G
end PadicSections
