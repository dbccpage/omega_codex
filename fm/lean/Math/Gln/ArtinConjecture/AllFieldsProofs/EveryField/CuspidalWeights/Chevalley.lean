import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassicalPointWeights.ChevalleyLemma
open IsLocalRing

variable {R R' : Type} [CommRing R] [CommRing R']

theorem map_mem_pow [IsLocalRing R] [IsLocalRing R'] (f : R →+* R') [IsLocalHom f] {m : ℕ} {x : R}
    (h : x ∈ maximalIdeal R ^ m) : f x ∈ maximalIdeal R' ^ m := by
  have h1 : (maximalIdeal R).map f ≤ maximalIdeal R' := Ideal.map_le_iff_le_comap.2 fun y hy => map_nonunit f y hy
  have h2 := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 m h2

theorem chevalley_comap_maximalIdeal_pow_le [ArtinSoluble.CA.IsCNL R] [ArtinSoluble.CA.IsCNL R'] (f : R →+* R') (inj : Function.Injective f) (m : ℕ) :
    ∃ M, (maximalIdeal R' ^ M).comap f ≤ maximalIdeal R ^ m := by
  refine ArtinSoluble.CA.chevalley (fun M => (maximalIdeal R' ^ M).comap f) ?_ ?_ m
  · exact fun a b => ⟨max a b, Ideal.comap_mono (Ideal.pow_le_pow_right (le_max_left a b)),
      Ideal.comap_mono (Ideal.pow_le_pow_right (le_max_right a b))⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_iInf] at hx
    have : f x ∈ (⨅ M, maximalIdeal R' ^ M) := Ideal.mem_iInf.2 fun M => hx M
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R').ne_top, Ideal.mem_bot] at this
    exact (Submodule.mem_bot R).2 (inj (by rw [this, map_zero]))

end ArtinAllFieldsProofs.ClassicalPointWeights.ChevalleyLemma
