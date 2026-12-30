import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.FreeTensorExactness

open LinearMap

section

variable {R : Type*} [CommRing R] {L M N A : Type*}
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A]

theorem ker_retraction (g : M →ₗ[R] N) [Module.Projective R (range g)] :
    ∃ r : M →ₗ[R] ker g, r.comp (ker g).subtype = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict
    (LinearMap.id : range g →ₗ[R] range g) g.surjective_rangeRestrict
  have hmem : ∀ x, ((LinearMap.id : M →ₗ[R] M) - s.comp g.rangeRestrict) x ∈ ker g := fun x => by
    have h : g.rangeRestrict (s (g.rangeRestrict x)) = g.rangeRestrict x :=
      LinearMap.congr_fun hs _
    have h' : g (s (g.rangeRestrict x)) = g x := congrArg Subtype.val h
    simp [h']
  refine ⟨((LinearMap.id : M →ₗ[R] M) - s.comp g.rangeRestrict).codRestrict (ker g) hmem, ?_⟩
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h : g.rangeRestrict (x : M) = 0 := Subtype.ext x.2
  simp [h]

theorem range_rTensor_eq (e : L →ₗ[R] M) (f : M →ₗ[R] N) (h : range e = ker f)
    (r : N →ₗ[R] range f) (hr : r.comp (range f).subtype = LinearMap.id) :
    range (e.rTensor A) = ker (f.rTensor A) := by
  have hex : Function.Exact e f.rangeRestrict :=
    LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, h])
  have h1 := LinearMap.exact_iff.mp (rTensor_exact A hex f.surjective_rangeRestrict)
  have hinj : ker ((range f).subtype.rTensor A) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    refine Function.LeftInverse.injective (g := r.rTensor A) fun x => ?_
    rw [← LinearMap.rTensor_comp_apply, hr, LinearMap.rTensor_id, LinearMap.id_apply]
  have hf : f.rTensor A = ((range f).subtype.rTensor A).comp (f.rangeRestrict.rTensor A) := by
    rw [← LinearMap.rTensor_comp, LinearMap.subtype_comp_codRestrict]
  rw [hf, LinearMap.ker_comp, hinj, Submodule.comap_bot, h1]

end

section

variable {R : Type*} [CommRing R] {M : ℕ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, Module.Projective R (M i)]

theorem projective_range (d : ∀ i : ℕ, M (i + 1) →ₗ[R] M i) (ε : M 0 →ₗ[R] R)
    (hε : Function.Surjective ε) (h0 : range (d 0) = ker ε)
    (hd : ∀ i : ℕ, range (d (i + 1)) = ker (d i)) :
    ∀ i : ℕ, Module.Projective R (range (d i)) := by
  intro i
  induction i with
  | zero =>
    have : Module.Projective R (range ε) :=
      Module.Projective.of_equiv (LinearEquiv.ofTop (range ε) (range_eq_top.mpr hε)).symm
    obtain ⟨r, hr⟩ := ker_retraction ε
    rw [h0]
    exact Module.Projective.of_split (ker ε).subtype r hr
  | succ i ih =>
    obtain ⟨r, hr⟩ := ker_retraction (d i)
    rw [hd i]
    exact Module.Projective.of_split (ker (d i)).subtype r hr

theorem exact_rTensor (d : ∀ i : ℕ, M (i + 1) →ₗ[R] M i) (ε : M 0 →ₗ[R] R)
    (A : Type*) [AddCommGroup A] [Module R A]
    (hε : Function.Surjective ε) (h0 : range (d 0) = ker ε)
    (hd : ∀ i : ℕ, range (d (i + 1)) = ker (d i)) :
    Function.Surjective (ε.rTensor A) ∧
      range ((d 0).rTensor A) = ker (ε.rTensor A) ∧
      ∀ i : ℕ, range ((d (i + 1)).rTensor A) = ker ((d i).rTensor A) := by
  refine ⟨LinearMap.rTensor_surjective A hε, ?_, fun i => ?_⟩
  · exact (LinearMap.exact_iff.mp
      (rTensor_exact A (LinearMap.exact_iff.mpr h0.symm) hε)).symm
  · obtain ⟨r, hr⟩ : ∃ r : M i →ₗ[R] range (d i),
        r.comp (range (d i)).subtype = LinearMap.id := by
      cases i with
      | zero =>
        have : Module.Projective R (range ε) :=
          Module.Projective.of_equiv (LinearEquiv.ofTop (range ε) (range_eq_top.mpr hε)).symm
        rw [h0]
        exact ker_retraction ε
      | succ j =>
        have := projective_range d ε hε h0 hd j
        rw [hd j]
        exact ker_retraction (d j)
    exact range_rTensor_eq (d (i + 1)) (d i) (hd i) r hr

end

end ArtinAllFieldsLemmas.FreeTensorExactness

theorem ArtinAllFieldsProofs.Dim.actTensor_holds : ArtinAllFieldsProofs.Dim.ActTensor := by
  unfold ArtinAllFieldsProofs.Dim.ActTensor
  intro M _ _ d ε A _ hε h0 hd
  exact ArtinAllFieldsLemmas.FreeTensorExactness.exact_rTensor d ε A hε h0 hd
