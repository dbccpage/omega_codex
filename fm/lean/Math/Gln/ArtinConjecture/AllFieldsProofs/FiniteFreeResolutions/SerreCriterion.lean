import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.DepthZero
import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.ResidueFieldSplitting
import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.RegularQuotient
import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.SerreRegularLocalLemmas
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack

open IsLocalRing

noncomputable def residueMap (A : Type) [CommRing A] [IsLocalRing A] : (Fin 1 → A) →ₗ[A] ResidueField A :=
  Algebra.linearMap A (ResidueField A) ∘ₗ LinearMap.proj 0

theorem residueMap_surjective (A : Type) [CommRing A] [IsLocalRing A] : Function.Surjective (residueMap A) := by
  intro z
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨fun _ => a, rfl⟩

noncomputable def kerResidueMapEquiv (A : Type) [CommRing A] [IsLocalRing A] :
    LinearMap.ker (residueMap A) ≃ₗ[A] maximalIdeal A :=
  (LinearEquiv.funUnique (Fin 1) A A).ofSubmodules _ _ (by
    ext a
    constructor
    · rintro ⟨v, hv, rfl⟩
      have : residue A (v 0) = 0 := hv
      exact (residue_eq_zero_iff _).1 this
    · intro ha
      refine ⟨fun _ => a, ?_, rfl⟩
      show residue A a = 0
      exact (residue_eq_zero_iff _).2 ha)

theorem serre {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {n : ℕ}
    (h : HasFiniteFreeResolution₂ A (ResidueField A) n) : IsRegularLocalRing A := by
  induction n generalizing A with
  | zero => exact isRegularLocalRing_of_maximalIdeal_eq_bot (maximalIdeal_eq_bot_of_free h.2)
  | succ n ih =>
    by_cases hm0 : maximalIdeal A = ⊥
    · exact isRegularLocalRing_of_maximalIdeal_eq_bot hm0
    by_cases hass : maximalIdeal A ∈ associatedPrimes A A
    · exact isRegularLocalRing_of_maximalIdeal_eq_bot
        (maximalIdeal_eq_bot_of_free (free_of_depth_zero hass h))
    obtain ⟨x, hx, hx2, reg⟩ := exists_regular_not_mem_sq hm0 hass
    haveI : IsLocalRing (A ⧸ Ideal.span {x}) := isLocalRing_quotient_span hx
    have hm : HasFiniteFreeResolution₂ A (maximalIdeal A) n :=
      (HasFiniteFreeResolution₂.ker_of_surjective h (residueMap A) (residueMap_surjective A)).of_linearEquiv (kerResidueMapEquiv A)
    have hreg : IsSMulRegular (maximalIdeal A) x := fun a b hab => Subtype.ext (reg (congrArg Subtype.val hab))
    have hq := HasFiniteFreeResolution₂.hasFiniteFreeResolution_quotient_regular hx reg hreg hm
    obtain ⟨p, q, hpq, ⟨e⟩⟩ := split hx hx2 reg
    have h1 : HasFiniteFreeResolution₂ (A ⧸ Ideal.span {x}) (p × q) n := hq.of_linearEquiv (Submodule.prodEquivOfIsCompl p q hpq).symm
    have h2 : HasFiniteFreeResolution₂ (A ⧸ Ideal.span {x}) (ResidueField (A ⧸ Ideal.span {x})) n := (HasFiniteFreeResolution₂.of_prod_left h1).of_linearEquiv e
    haveI := ih h2
    exact isRegularLocalRing_of_quotient hx reg

end ArtinAllFieldsProofs.HomStack
