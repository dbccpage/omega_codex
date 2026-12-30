import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.Layers
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.SmithTheorem
namespace ArtinAllFields.Tr

variable {p n : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {Λ : Type} [CommGroup Λ] {σ : MulAut Λ}

theorem Tower.exists_cut (hp : p ≠ 2) (T : Tower p κ n σ) {R : Type} [CommRing R] (φ : WittVector p κ →+* R) (f : MonoidAlgebra R Λ)
    (hf : f ∈ AddSubmonoid.closure (Set.range fun x : κˣ × Λ => MonoidAlgebra.single x.2 (φ (teich p κ x.1)))) :
    ∃ T' : Tower p κ n σ, ∀ k ≤ n,
      IsKoszul ((List.range (p ^ k)).map fun j => MonoidAlgebra.mapDomainRingHom _ (σ ^ j).toMonoidHom f) (T.H φ k) (T'.H φ k) := by
  obtain ⟨r, m, rfl⟩ := SimplicialKoszul.exists_elt_eq_of_mem_closure hp φ hf
  exact ⟨T.cut m, fun k hk => T.isKoszul_cut m hp φ hk⟩

end ArtinAllFields.Tr
