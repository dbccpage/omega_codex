import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldIsomorphism.Degrees

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k k' L : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]

def PlaceEquivOfConstantFieldEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c) :
    HPlace k' L ≃ HPlace k L :=
  Equiv.ofBijective _ ⟨placeOfConstantFieldEquiv_inj e he, placeOfConstantFieldEquiv_surj e he⟩

theorem deg_equivMapDomain_constantFieldChange (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (D : HDiv k' L) : HDiv.deg (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D) = HDiv.deg D := by
  unfold HDiv.deg
  rw [Finsupp.sum_equivMapDomain]
  congr 1; funext V n
  exact congrArg (fun d : ℕ => n * (d : ℤ)) (deg_placeOfConstantFieldEquiv e he V)

theorem inL_equivMapDomain_iff_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (D : HDiv k' L) (f : L) : InL (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D) f ↔ InL D f := by
  constructor
  · intro h V t ht
    have := h (PlaceEquivOfConstantFieldEquiv e he V) t ht
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at this
    exact this
  · intro h V t ht
    obtain ⟨V', rfl⟩ := (PlaceEquivOfConstantFieldEquiv e he).surjective V
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    exact h V' t ht

def SubmoduleOfConstantFieldEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (P : Submodule k' L) : Submodule k L where
  carrier := P
  add_mem' := P.add_mem
  zero_mem' := P.zero_mem
  smul_mem' c x hx := by rw [smul_eq_smul_of_constantEquiv e he]; exact P.smul_mem _ hx

theorem algebraMap_constantEquiv_symm (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c) :
    ∀ c, algebraMap k L (e.symm c) = algebraMap k' L c := fun c => by rw [← he, e.apply_symm_apply]

theorem coe_span_eq_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (s : Set L) : ((Submodule.span k s : Submodule k L) : Set L) = Submodule.span k' s := by
  apply Set.Subset.antisymm
  · exact (Submodule.span_le (p := SubmoduleOfConstantFieldEquiv e he (Submodule.span k' s))).2 Submodule.subset_span
  · exact (Submodule.span_le (p := SubmoduleOfConstantFieldEquiv e.symm (algebraMap_constantEquiv_symm e he)
      (Submodule.span k s))).2 Submodule.subset_span

theorem riemannRochSpace_equivMapDomain_constantFieldChange (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (D : HDiv k' L) :
    ((LSp (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D) : Submodule k L) : Set L) = LSp D := by
  unfold LSp
  rw [coe_span_eq_of_constantEquiv e he]
  congr 2
  ext f; exact inL_equivMapDomain_iff_of_constantEquiv e he D f

theorem isGenus_iff_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (g : ℤ) : IsGenus k L g ↔ IsGenus k' L g := by
  have key : ∀ D : HDiv k' L,
      HDiv.deg (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D) = HDiv.deg D ∧
      (FiniteDimensional k (LSp (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D)) ↔
        FiniteDimensional k' (LSp D)) ∧
      Module.finrank k (LSp (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D)) =
        Module.finrank k' (LSp D) :=
    fun D => ⟨deg_equivMapDomain_constantFieldChange e he D, finiteDimensional_iff_of_constantEquiv e he _ _ (riemannRochSpace_equivMapDomain_constantFieldChange e he D),
      finrank_eq_of_constantEquiv e he _ _ (riemannRochSpace_equivMapDomain_constantFieldChange e he D)⟩
  have back : ∀ D : HDiv k L, D = Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he)
      (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he).symm D) := by
    intro D; ext V; simp [Finsupp.equivMapDomain_apply]
  constructor
  · rintro ⟨h1, D, hD⟩
    refine ⟨fun D' => ?_, Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he).symm D, ?_⟩
    · obtain ⟨a, b, c⟩ := key D'
      obtain ⟨h2, h3⟩ := h1 (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D')
      exact ⟨b.1 h2, by rw [← a, ← c]; exact h3⟩
    · obtain ⟨a, -, c⟩ := key (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he).symm D)
      rw [← a, ← c, ← back]; exact hD
  · rintro ⟨h1, D', hD⟩
    refine ⟨fun D => ?_, Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he) D', ?_⟩
    · rw [back D]
      obtain ⟨a, b, c⟩ := key (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he).symm D)
      obtain ⟨h2, h3⟩ := h1 (Finsupp.equivMapDomain (PlaceEquivOfConstantFieldEquiv e he).symm D)
      exact ⟨b.2 h2, by rw [a, c]; exact h3⟩
    · obtain ⟨a, -, c⟩ := key D'
      rw [a, c]; exact hD

end

end G
end PadicSections
