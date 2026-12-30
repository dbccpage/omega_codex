import Mathlib

namespace PadicSections
namespace G

open exteriorPower Set.powersetCard

theorem not_linearIndependent_iff_minors_eq_zero {k U : Type} [Field k] [AddCommGroup U] [Module k U] {N n : ℕ}
    (b : Module.Basis (Fin N) k U) (v : Fin n → U) :
    ¬ LinearIndependent k v ↔ ∀ s : Set.powersetCard (Fin N) n,
      (Matrix.of fun i j => b.coord (ofFinEmbEquiv.symm s j) (v i)).det = 0 := by
  constructor
  · intro hv s
    rw [← ιMultiDual_apply_ιMulti, AlternatingMap.map_linearDependent (ιMulti k n) v hv, map_zero]
  · intro h hv
    have hfam := ιMulti_family_linearIndependent_field (K := k) (n := n) hv
    let s0 : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp [Set.powersetCard]⟩
    have h0 := hfam.ne_zero s0
    have hσ : ofFinEmbEquiv.symm s0 = RelEmbedding.refl (α := Fin n) (· ≤ ·) := by
      rw [ofFinEmbEquiv_symm_apply]
      symm
      exact Finset.orderEmbOfFin_unique' _ (fun x => by simp [s0])
    have h1 : ιMulti k n v ≠ 0 := by
      simpa [ιMulti_family, hσ] using h0
    apply h1
    apply (b.exteriorPower n).repr.injective
    ext s
    rw [basis_repr_apply, ιMultiDual_apply_ιMulti, h s]
    simp

end G
end PadicSections
