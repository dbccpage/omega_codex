import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.FiniteOverBase
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.JointCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.MinimalPrimeLifting
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem fin_pts {A X K : Type} [CommRing A] [CommRing X] [Algebra A X] [Module.Finite A X] [Field K]
    (x : A →+* K) : {ψ : X →+* K | ψ.comp (algebraMap A X) = x}.Finite := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := X)
  haveI : Algebra.IsIntegral A X := Algebra.IsIntegral.of_finite A X
  have hint : ∀ g : X, IsIntegral A g := fun g => Algebra.IsIntegral.isIntegral g
  choose p hpm hp using hint
  let R : s → Set K := fun g => {r | ((p g).map x).IsRoot r}
  have hR : ∀ g, (R g).Finite := fun g =>
    Polynomial.finite_setOf_isRoot ((hpm g).map x).ne_zero
  let F : (X →+* K) → (s → K) := fun ψ g => ψ g
  have hinj : Set.InjOn F {ψ : X →+* K | ψ.comp (algebraMap A X) = x} := by
    intro ψ₁ h₁ ψ₂ h₂ he
    have hagree : ∀ g ∈ s, ψ₁ g = ψ₂ g := fun g hg => congrFun he ⟨g, hg⟩
    refine RingHom.ext fun z => ?_
    have hz : z ∈ Submodule.span A (s : Set X) := by rw [hs]; trivial
    induction hz using Submodule.span_induction with
    | mem g hg => exact hagree g hg
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | smul a u _ hu =>
      rw [Algebra.smul_def, map_mul, map_mul, hu]
      congr 1
      exact (RingHom.congr_fun h₁ a).trans (RingHom.congr_fun h₂ a).symm
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.Finite.pi (t := R) hR).subset ?_
  rintro _ ⟨ψ, hψ, rfl⟩ g _
  show ((p g).map x).IsRoot (ψ g)
  have h0 := congrArg ψ (hp g)
  rw [map_zero, Polynomial.hom_eval₂] at h0
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← h0]
  congr 1
  exact hψ.symm

end ArtinGaloisProofs.MinimalPrimeLifting
