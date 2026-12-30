import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.RootsOfRoots

theorem main : GeneralLinearForms.ProductsFromTransfers.IteratedNthRoots := by
  intro f f' z hf hf'
  have h1 : (X ^ f' - C z : ℂ[X]) = ((nthRoots f' z).map (X - C ·)).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_X_pow_sub_C z hf'.ne')
  have h2 : (X ^ (f * f') - C z : ℂ[X]) = ((nthRoots f' z).map fun w => (X ^ f - C w : ℂ[X])).prod := by
    have := congrArg (fun p : ℂ[X] => p.comp (X ^ f)) h1
    simp only [multiset_prod_comp, Multiset.map_map, Function.comp_def, sub_comp, pow_comp, X_comp,
      C_comp, ← pow_mul] at this
    exact this
  symm
  rw [nthRoots, h2, roots_multiset_prod, Multiset.bind_map]
  · rfl
  · intro h0
    obtain ⟨w, _, hw⟩ := Multiset.mem_map.1 h0
    exact X_pow_sub_C_ne_zero hf w hw

end GeneralLinearForms.Proofs₂.RootsOfRoots
