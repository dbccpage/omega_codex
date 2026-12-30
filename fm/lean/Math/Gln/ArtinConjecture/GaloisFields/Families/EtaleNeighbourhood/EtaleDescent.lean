import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.EtaleAlongSection
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63u
open ArtinGalois.Fam

section
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {b : Bse D c}
  {B' : Type} [CommRing B'] [Algebra b.A B'] {A2 : Type} [CommRing A2] {f2 : A2 →+* B'} {I : Ideal A2}
  {θ : bT D c →+* A2 ⧸ I} {e : List (bT D c × A2)} {s2 : bS D c →+* A2}

theorem img_open [Algebra.Etale b.A B'] :
    IsOpen ((PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := b.A) (A := B') (B := b.X C)).toRingHom) ''
      {P | Eel C b f2 e ∉ P.asIdeal}) := by
  set κ := Algebra.TensorProduct.comm b.A B' (b.X C)
  have hir : (Algebra.TensorProduct.includeRight (R := b.A) (A := B') (B := b.X C)).toRingHom =
      (κ.symm.toRingEquiv.toRingHom).comp (algebraMap (b.X C) (b.X C ⊗[b.A] B')) := by
    refine RingHom.ext fun x => ?_
    show (1 : B') ⊗ₜ[b.A] x = κ.symm (algebraMap (b.X C) (b.X C ⊗[b.A] B') x)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [AlgEquiv.eq_symm_apply]; rfl
  have : (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := b.A) (A := B') (B := b.X C)).toRingHom) ''
      {P | Eel C b f2 e ∉ P.asIdeal} = (PrimeSpectrum.comap (algebraMap (b.X C) (b.X C ⊗[b.A] B'))) ''
      (PrimeSpectrum.basicOpen (κ (Eel C b f2 e)) : Set (PrimeSpectrum (b.X C ⊗[b.A] B'))) := by
    ext Q
    constructor
    · rintro ⟨P, hP, rfl⟩
      refine ⟨PrimeSpectrum.comap κ.symm.toRingEquiv.toRingHom P, ?_, ?_⟩
      · rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        show κ.symm (κ (Eel C b f2 e)) ∉ P.asIdeal
        simpa using hP
      · rw [hir]; rfl
    · rintro ⟨P, hP, rfl⟩
      refine ⟨PrimeSpectrum.comap κ.toRingEquiv.toRingHom P, ?_, ?_⟩
      · exact (PrimeSpectrum.mem_basicOpen _ _).1 hP
      · rw [hir]
        refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
        simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  rw [this]
  exact etale_open b.A B' (b.X C) _ (PrimeSpectrum.isOpen_basicOpen)

end
end ArtinGaloisProofs.f6_63u
