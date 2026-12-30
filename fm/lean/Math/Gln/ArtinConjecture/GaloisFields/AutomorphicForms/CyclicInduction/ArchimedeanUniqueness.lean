import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CuspidalInduction
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam

theorem exists_restrict (L : Fld) [NumberField L] (σ : AbsGaloisRat) (h : ∀ x ∈ L, σ x ∈ L) :
    ∃ s : L ≃+* L, ∀ x : L, (s x : Qb) = σ x := by
  let f : L →ₐ[ℚ] L := ((σ.toAlgHom.comp L.val).codRestrict L.toSubalgebra fun x => h x x.2)
  have hb : Function.Bijective f := Algebra.IsAlgebraic.algHom_bijective f
  exact ⟨(AlgEquiv.ofBijective f hb).toRingEquiv, fun x => rfl⟩

theorem archimedean_parameter_unique_up_to_sign (hSmo : StrongMultiplicityOneHypothesis) {L : Fld} [NumberField L] [IsTotallyComplex L] (χ : RamanujanSelberg.G L 1 → ℂ) (hχ : IsAlmostSphericalCuspForm χ)
    (e : L →+* ℂ) (P Q : Multiset (ℤ × ℂ)) (hP : HasEmbeddingParameter e χ P) (hQ : HasEmbeddingParameter e χ Q) :
    P = Q ∨ P.map (fun x => (-x.1, x.2)) = Q.map (fun x => (-x.1, x.2)) := by
  have hw : (InfinitePlace.mk e).IsComplex := IsTotallyComplex.isComplex _
  have hu := (hSmo L 1 χ one_pos hχ).2.1 (InfinitePlace.mk e) hw
  rcases InfinitePlace.embedding_mk_eq e with h | h
  · exact Or.inl (hu.unique ((hP _ hw).1 h.symm) ((hQ _ hw).1 h.symm))
  · have h' : e = ComplexEmbedding.conjugate (InfinitePlace.mk e).embedding := by
      rw [h]; ext x; simp
    exact Or.inr (hu.unique ((hP _ hw).2 h') ((hQ _ hw).2 h'))

end ArtinGaloisProofs.CuspidalInduction
