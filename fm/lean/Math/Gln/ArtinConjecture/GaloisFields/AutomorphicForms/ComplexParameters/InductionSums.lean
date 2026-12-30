import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.BaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.F8B_inf
open DworkFamily.St (Fld)

theorem pExponents_sum {ι : Type} (s : Finset ι) (F : ι → Multiset (ℤ × ℂ)) :
    AutomorphicRepresentationsGL.pz (∑ i ∈ s, F i) = ∑ i ∈ s, AutomorphicRepresentationsGL.pz (F i) := by
  unfold AutomorphicRepresentationsGL.pz
  exact map_sum (Multiset.mapAddMonoidHom _) F s

theorem qExponents_sum {ι : Type} (s : Finset ι) (F : ι → Multiset (ℤ × ℂ)) :
    AutomorphicRepresentationsGL.antiholomorphicExponents (∑ i ∈ s, F i) = ∑ i ∈ s, AutomorphicRepresentationsGL.antiholomorphicExponents (F i) := by
  unfold AutomorphicRepresentationsGL.antiholomorphicExponents
  exact map_sum (Multiset.mapAddMonoidHom _) F s

theorem sum_conj {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (e : K →+* ℂ) (F : (K' →+* ℂ) → Multiset ℂ) :
    ∑ e' with ArtinGalois.Fam.rs h e' = ComplexEmbedding.conjugate e, F e' =
      ∑ e' with ArtinGalois.Fam.rs h e' = e, F (ComplexEmbedding.conjugate e') := by
  symm
  refine Finset.sum_nbij' ComplexEmbedding.conjugate ComplexEmbedding.conjugate ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← conjugate_restrictEmbedding, ha]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← conjugate_restrictEmbedding, ha]
    exact ComplexEmbedding.involutive_conjugate (K := K) e
  · intro a _
    exact ComplexEmbedding.involutive_conjugate (K := K') a
  · intro a _
    exact ComplexEmbedding.involutive_conjugate (K := K') a
  · intro a _
    rfl

theorem exists_place_of_eventually_cofinite₂ {K : Type} [Field K] [NumberField K] {p : RamanujanSelberg.Pl K → Prop} (hp : ∀ᶠ v in cofinite, p v) :
    ∃ v, p v := by
  haveI : Infinite (RamanujanSelberg.Pl K) := SymplecticTransfer.infPl
  exact hp.exists

end ArtinGaloisProofs.F8B_inf
