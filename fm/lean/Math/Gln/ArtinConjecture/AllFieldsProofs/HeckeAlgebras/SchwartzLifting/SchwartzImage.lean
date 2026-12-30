import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.SchwartzImageLemmas
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsLemmas.ProjectionSchwartzTorsion
open ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : ℕ) {O V M : Type}
  [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
  (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O)

theorem e_mem (h : SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell) (hM : ∃ n : ℕ, ∀ m : M, (p : O) ^ n • m = 0)
    (l : ℕ) (F : G → V ⊗[O] M) (hF : F ∈ SchwartzLifting.A M J σ) : SchwartzLifting.e N J t l ell F ∈ SchwartzModule.sub M N J0 lam := by
  obtain ⟨n, hn⟩ := hM
  exact main h.closedN h.openJ hJ0 lam h.normN h.normJ0 h.commJ0 h.functional_invariant h.functional_character _ hn (h.cont n) l hF

theorem e_mem_finite [Fact p.Prime] [Algebra ℤ_[p] O] [Finite M] (h : SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell)
    (l : ℕ) (F : G → V ⊗[O] M) (hF : F ∈ SchwartzLifting.A M J σ) : SchwartzLifting.e N J t l ell F ∈ SchwartzModule.sub M N J0 lam :=
  e_mem p N J Jm J0 t σ hJm hJ0 lam v ell h (killed p) l F hF

end ArtinAllFieldsLemmas.ProjectionSchwartzTorsion
end
