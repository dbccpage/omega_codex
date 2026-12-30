import Mathlib

namespace PadicSections
namespace G

theorem injective_of_surjective_of_inv_frobenius_semilinear (p : ℕ) (k W : Type) [Field k] [CharP k p] [PerfectRing k p]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (hp : p.Prime) (ψ : W →+ W)
    (hs : ∀ (c : k) (w : W), ψ (c ^ p • w) = c • ψ w) (hsurj : Function.Surjective ψ) :
    Function.Injective ψ := by
  have := Fact.mk hp
  let b := Module.finBasis k W
  let e : Fin (Module.finrank k W) → W := fun i => ψ (b i)
  let r : k → k := fun c => (frobeniusEquiv k p).symm c
  have hr : ∀ c, r c ^ p = c := fun c => by
    have := (frobeniusEquiv k p).apply_symm_apply c
    rwa [frobeniusEquiv_apply, frobenius_def] at this
  have hψ : ∀ w, ψ w = ∑ i, r (b.repr w i) • e i := by
    intro w
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hr (b.repr w i)]
    rw [hs]
  have hspan : ⊤ ≤ Submodule.span k (Set.range e) := by
    intro v _
    obtain ⟨w, rfl⟩ := hsurj v
    rw [hψ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent k e :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (Fintype.card_fin _)
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [hψ] at hw
  have h0 := (Fintype.linearIndependent_iff.1 hli) _ hw
  have h1 : ∀ i, b.repr w i = 0 := fun i => by rw [← hr (b.repr w i), h0 i, zero_pow hp.ne_zero]
  exact b.ext_elem fun i => by rw [h1 i, map_zero, Finsupp.zero_apply]

end G
end PadicSections
