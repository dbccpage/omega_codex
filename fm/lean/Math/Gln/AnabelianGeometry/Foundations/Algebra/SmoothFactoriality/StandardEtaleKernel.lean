import Mathlib

noncomputable section
open Classical Polynomial

namespace PadicSections.G.FunctionFieldLanglands.KernelOfAeval

theorem ker_aeval {R0 S : Type} [CommRing R0] [CommRing S] [Algebra R0 S]
    (Pr : StandardEtalePresentation R0 S) (q : R0[X]) (hq : aeval Pr.x q = 0) :
    ∃ j : ℕ, Pr.f ∣ Pr.g ^ j * q := by
  let e := Pr.equivRing.trans Pr.P.equivAwayAdjoinRoot
  have hex : e Pr.x = algebraMap (AdjoinRoot Pr.f) (Localization.Away (AdjoinRoot.mk Pr.f Pr.g))
      (AdjoinRoot.root Pr.f) := by
    simp [e, StandardEtalePresentation.equivRing_x, StandardEtalePair.equivAwayAdjoinRoot]
    exact StandardEtalePair.lift_X _ _ _
  have h1 : algebraMap (AdjoinRoot Pr.f) (Localization.Away (AdjoinRoot.mk Pr.f Pr.g))
      (AdjoinRoot.mk Pr.f q) = 0 := by
    have := congrArg e hq
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hex, Polynomial.aeval_algebraMap_apply,
      AdjoinRoot.aeval_eq] at this
    exact this
  obtain ⟨⟨_, j, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (AdjoinRoot.mk Pr.f Pr.g))
    (Localization.Away (AdjoinRoot.mk Pr.f Pr.g)) _).1 h1
  refine ⟨j, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, map_mul, map_pow]
  exact hm

end PadicSections.G.FunctionFieldLanglands.KernelOfAeval
