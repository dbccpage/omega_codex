import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.NoetherDeuring
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.IntegerApproximation
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter
noncomputable section
namespace ArtinGaloisProofs.NoetherDeuringDescent
variable {p : ℕ} [Fact p.Prime]

theorem sub_mem_max {K A : Type} [Field K] [CommRing A] [IsLocalRing A] [Algebra K A] (x : A →ₐ[K] K) (v : A) :
    v - algebraMap K A (x v) ∈ maximalIdeal A := by
  have hker : RingHom.ker (x : A →+* K) ≠ ⊤ := by
    intro h
    have : (1 : A) ∈ RingHom.ker (x : A →+* K) := h ▸ Submodule.mem_top
    simp at this
  apply IsLocalRing.le_maximalIdeal hker
  rw [RingHom.mem_ker]
  simp

theorem exists_pt {K A : Type} [Field K] [CommRing A] [IsLocalRing A] [Algebra K A]
    (hres : ∀ a : A, ∃ e : K, a - algebraMap K A e ∈ maximalIdeal A) : Nonempty (A →ₐ[K] K) := by
  let Q := A ⧸ maximalIdeal A
  have hb : Function.Bijective (Algebra.ofId K Q) := by
    refine ⟨(algebraMap K Q).injective, fun k => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k
    obtain ⟨e, he⟩ := hres a
    refine ⟨e, ?_⟩
    rw [Algebra.ofId_apply]
    show Ideal.Quotient.mk (maximalIdeal A) (algebraMap K A e) = _
    exact (Ideal.Quotient.eq.2 he).symm
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K Q) hb).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K _)⟩

end ArtinGaloisProofs.NoetherDeuringDescent
