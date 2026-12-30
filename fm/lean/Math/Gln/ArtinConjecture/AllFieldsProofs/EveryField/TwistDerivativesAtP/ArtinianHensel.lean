import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.HenselUniqueness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.KuranishiAtP
open Polynomial IsLocalRing ArtinAllFields.EF.LocalAtP

variable {κ : Type} [Field κ] (R : ArtinLocalAlgebra κ)

theorem ker_residueMap₂ : RingHom.ker (R.r : R.S →+* κ) = maximalIdeal R.S := by
  have hs : Function.Surjective (R.r : R.S →+* κ) := fun c => ⟨algebraMap κ R.S c, R.r.commutes c⟩
  have := RingHom.ker_isMaximal_of_surjective (R.r : R.S →+* κ) hs
  exact IsLocalRing.eq_maximalIdeal this

theorem residueMap_eq_zero_iff₂ {x : R.S} : R.r x = 0 ↔ x ∈ maximalIdeal R.S := by
  rw [← ker_residueMap₂ R, RingHom.mem_ker]; rfl

theorem residueMap_ne_zero_iff {x : R.S} : R.r x ≠ 0 ↔ IsUnit x := by
  rw [Ne, residueMap_eq_zero_iff₂, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem residueMap_eq_iff₂ {x y : R.S} : R.r x = R.r y ↔ x - y ∈ maximalIdeal R.S := by
  rw [← residueMap_eq_zero_iff₂, map_sub, sub_eq_zero]

theorem isNilpotent_maximalIdeal_artinian : IsNilpotent (maximalIdeal R.S) := by
  have : IsArtinianRing R.S := IsArtinianRing.of_finite κ R.S
  have := IsArtinianRing.isNilpotent_jacobson_bot (R := R.S)
  rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this

theorem residueMap_eval_congr (P : R.S[X]) {x y : R.S} (h : R.r x = R.r y) : R.r (P.eval x) = R.r (P.eval y) :=
  (residueMap_eq_iff₂ R).mpr (bEval_sub_mem P ((residueMap_eq_iff₂ R).mp h))

theorem artinInducedLFunctionRoots_hensel (Q : R.S[X]) (b0 : R.S) (h0 : R.r (Q.eval b0) = 0) (h1 : R.r (Q.derivative.eval b0) ≠ 0) :
    ∃ b, Q.IsRoot b ∧ R.r b = R.r b0 := by
  obtain ⟨b, hb, hm⟩ := bHensel_nil (isNilpotent_maximalIdeal_artinian R) Q b0 ((residueMap_eq_zero_iff₂ R).mp h0) ((residueMap_ne_zero_iff R).mp h1)
  exact ⟨b, hb, (residueMap_eq_iff₂ R).mpr hm⟩

theorem artinInducedLFunctionRoots_unique (Q : R.S[X]) {b b' : R.S} (hb : Q.IsRoot b) (hb' : Q.IsRoot b') (h : R.r b = R.r b')
    (h1 : R.r (Q.derivative.eval b) ≠ 0) : b = b' :=
  bHensel_unique Q hb hb' ((residueMap_eq_iff₂ R).mp h.symm) ((residueMap_ne_zero_iff R).mp h1)

end ArtinAllFieldsProofs.KuranishiAtP
