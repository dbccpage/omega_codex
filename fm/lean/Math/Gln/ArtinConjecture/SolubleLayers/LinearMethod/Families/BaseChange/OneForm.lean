import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.FormComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.BaseChangeEulerRoots
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.CentralWeil
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Schmidt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
namespace ArtinSoluble.L.Fam.LimitFormBaseChange
open Z (Form)
open Purity₂ (Reach)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {π π₁ : Form} {G : Subgroup GQ} {v : QPlace} {e : ℕ} {ω : GQ → ℂ_[p]}
  (hπ : IsBasic B W π)
include hπ

omit [IsIso B] in
theorem complex : NumberField.IsTotallyComplex π.K := ⟨fun w => NumberField.InfinitePlace.isComplex_iff.2 fun r => by
  let _ : Algebra π.K ℂ := w.embedding.toAlgebra
  obtain ⟨f, hf⟩ : ∃ f : Qb →+* ℂ, ∀ x : π.K, f x = w.embedding x := let f : Qb →ₐ[π.K] ℂ := IsAlgClosed.lift; ⟨f, f.commutes⟩
  obtain ⟨g, e⟩ := Z.Schmidt.exists_aut Qb.toC f
  have : g⁻¹ * Qb.conj * g ∈ π.G := fun x => g.symm_apply_eq.2 (Qb.toC.injective (show Qb.toC (Qb.conj (g x)) = _ by
    rw [Qb.toComplex_conj, e, hf]; exact RingHom.congr_fun r x))
  exact B.imaginary (by simpa using (Subgroup.normal_of_index_eq_two B.index).mem_comm (hπ.le_E this))⟩

end ArtinSoluble.L.Fam.LimitFormBaseChange
