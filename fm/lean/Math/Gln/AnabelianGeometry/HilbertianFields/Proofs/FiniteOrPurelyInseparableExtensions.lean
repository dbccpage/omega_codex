import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem hilbertianFiniteOrPurelyInseparable_of_tiedRange (hilbertianOfTiedRange_of_hilbertianOfTied : HilbertianFields.HilbertianOfTiedRange) : HilbertianFields.HilbertianFiniteOrPurelyInseparable := by
  intro K M _ _ _ hK h
  have : Algebra.IsAlgebraic K M := h.elim (fun _ => inferInstance) fun _ => inferInstance
  have : IsAlgClosure K (AlgebraicClosure M) := ⟨inferInstance, Algebra.IsAlgebraic.trans K M _⟩
  let i := IsScalarTower.toAlgHom K M (AlgebraicClosure M)
  refine hilbertianOfTiedRange_of_hilbertianOfTied K M (AlgebraicClosure M) hK (h.elim (fun _ => ?_) fun _ => isTiedToConjugates_of_not_movesSomePoint _ ?_)
  · classical
    let b := Module.finBasis K M
    refine ⟨∅, Finset.univ.image fun j => i (b j), by simp, ?_⟩
    rintro _ ⟨x, rfl⟩ a ha -
    exact LinearMap.congr_fun (b.ext (f₁ := (a.toAlgHom.comp i).toLinearMap) (f₂ := i.toLinearMap)
      fun j => ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) x
  rintro ⟨a, -, _, ⟨x, rfl⟩, n⟩
  exact n (AlgHom.congr_fun (Subsingleton.elim (a.toAlgHom.comp i) i) x)
end HilbertianFields.HilbertianProofs
