module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.SplittingCriterion
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.DerivationLift

@[expose] public section

namespace SmoothFamily

theorem smooth_of_derivations {k P C ι : Type*} [CommRing k] [CommRing P] [CommRing C]
    [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    [Algebra.FinitePresentation P C]
    (D : ι → Derivation k P P) (E : ι → Derivation k C C)
    (hE : ∀ i p, E i (algebraMap P C p) = algebraMap P C (D i p))
    (T : Submonoid C) (C' : Type*) [CommRing C'] [Algebra C C'] [Algebra P C']
    [IsScalarTower P C C'] [IsLocalization T C'] [Algebra.FormallySmooth P C']
    (hT : ∀ J : Ideal C, (∀ i, ∀ c ∈ J, E i c ∈ J) → (∃ t ∈ T, t ∈ J) → J = ⊤) :
    Algebra.Smooth P C := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType P C)
  let : Algebra (MvPolynomial (Fin n) P) C := φ.toRingHom.toAlgebra
  have : IsScalarTower P (MvPolynomial (Fin n) P) C :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (φ.commutes p).symm
  have : Algebra.Smooth P (MvPolynomial (Fin n) P) := {}
  have hφ' : Function.Surjective (algebraMap (MvPolynomial (Fin n) P) C) := hφ
  choose E' hEC hEφ using fun i ↦ exists_derivation_mvPolynomial_lift φ hφ (D i) (E i) (hE i)
  set I := RingHom.ker (algebraMap (MvPolynomial (Fin n) P) C)
  set J₀ := splittingIdeal P I
  have hJ₀ : ∀ i, ∀ s ∈ J₀, E' i s ∈ J₀ := fun i s hs ↦
    derivation_mem_splittingIdeal (E' i) (fun p ↦ ⟨D i p, (hEC i p).symm⟩)
      (fun f hf ↦ by
        change φ (E' i f) = 0
        rw [hEφ, show φ f = 0 from hf, map_zero])
      hs
  have hJ : J₀.map φ = ⊤ := by
    refine hT _ (fun i c hc ↦ ?_) ?_
    · obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hc
      rw [← hEφ]
      exact Ideal.mem_map_of_mem φ (hJ₀ i s hs)
    · obtain ⟨c, hc, hcT⟩ := exists_mem_splittingIdeal_of_isLocalization (P := P) hφ' T C'
      exact ⟨_, hcT, Ideal.mem_map_of_mem φ hc⟩
  obtain ⟨s, hs, hs1⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp
    (hJ ▸ Submodule.mem_top : (1 : C) ∈ J₀.map φ)
  have h1 : (1 : MvPolynomial (Fin n) P) ∈ J₀ := by
    have hI : 1 - s ∈ I := by
      change φ (1 - s) = 0
      rw [map_sub, hs1, map_one, sub_self]
    simpa using J₀.add_mem hs (le_splittingIdeal I hI)
  have := formallySmooth_of_one_mem_splittingIdeal hφ' h1
  exact {}

end SmoothFamily
