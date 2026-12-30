import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.TorsionCyclic
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.TwistedRepresentation

noncomputable section

namespace PadicSections
namespace G

def pruferDualLatticeCoords (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J] {r : ℕ}
    (E : J ≃+ (Fin r → PadicQuotientInt l)) : (Fin r → ℤ_[l]) →ₗ[ℤ_[l]] (J →+ PadicQuotientInt l) where
  toFun v :=
    { toFun := fun x => ∑ i, v i • E x i
      map_zero' := by simp
      map_add' := by intro x y; simp [Finset.sum_add_distrib, smul_add] }
  map_add' v w := by ext x; simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by ext x; simp [Finset.smul_sum, mul_smul]

theorem pruferDualLatticeCoords_apply (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J] {r : ℕ}
    (E : J ≃+ (Fin r → PadicQuotientInt l)) (v : Fin r → ℤ_[l]) (x : J) :
    pruferDualLatticeCoords l E v x = ∑ i, v i • E x i := rfl

theorem pruferDualLatticeCoords_bij (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J] {r : ℕ}
    (E : J ≃+ (Fin r → PadicQuotientInt l)) (hE : PruferEndEqSmul) :
    Function.Bijective (pruferDualLatticeCoords l E) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    funext i
    apply eq_zero_of_smul_padicQuotientInt_eq_zero l
    intro d
    have := congrArg (fun φ : J →+ PadicQuotientInt l => φ (E.symm (Pi.single i d))) hv
    simpa [pruferDualLatticeCoords_apply, Pi.single_apply] using this
  · intro φ
    choose a ha using fun i => hE l (φ.comp (E.symm.toAddMonoidHom.comp (AddMonoidHom.single (fun _ : Fin r => PadicQuotientInt l) i)))
    refine ⟨a, ?_⟩
    ext x
    rw [pruferDualLatticeCoords_apply]
    have hx : x = E.symm (∑ i, Pi.single i (E x i)) := by
      rw [Finset.univ_sum_single]; simp
    conv_rhs => rw [hx]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (ha i (E x i)).symm

theorem pruferDual_lattice_free_finite_of_structure_of_end (hS : DivisiblePrimaryStructureCard) (hE : PruferEndEqSmul) : PruferDualLatticeFreeFinite := by
  intro l _ J _ hprim hdiv hfin
  obtain ⟨r, _, ⟨E⟩⟩ := hS l J hprim hdiv hfin
  let Ψ := LinearEquiv.ofBijective (pruferDualLatticeCoords l E) (pruferDualLatticeCoords_bij l E hE)
  exact ⟨Module.Free.of_equiv Ψ, Module.Finite.equiv Ψ⟩

end G
end PadicSections
