import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.RationalityReduction

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPowerCocycle

open B CurveTraceFormula

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem powConj_exists {Q : ℕ} {ph : RingAut (twT k L A l S)} (h : twFrob Q ph)
    (g : towerGaloisGroup₂ k L A l S) : ∃ g', twIsConj ph g g' := by
  obtain ⟨-, -, h3, -⟩ := h
  refine ⟨AlgEquiv.ofRingEquiv (f := (ph.symm.trans g.toRingEquiv).trans ph) ?_, fun x => rfl⟩
  intro a
  obtain ⟨b, hb⟩ := h3 a
  simp only [RingEquiv.trans_apply]
  rw [hb]
  erw [g.commutes b]
  rw [← hb]
  exact ph.apply_symm_apply _

theorem powConj_step {ph : RingAut (twT k L A l S)} (j : ℕ) {g h g' : towerGaloisGroup₂ k L A l S}
    (hgh : twIsConj ph g h) (hg : twIsConj (ph ^ (j + 1)) g g') : twIsConj (ph ^ j) h g' := by
  intro x
  rw [hg x, hgh]
  rfl

theorem powCoe (ph : RingAut (twT k L A l S)) (j : ℕ) : ⇑(ph ^ j) = (⇑ph)^[j] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ, ← ih]; rfl

theorem powFrob {Q : ℕ} {ph : RingAut (twT k L A l S)} (h : twFrob Q ph) (j : ℕ) (hj : 1 ≤ j) :
    twFrob (Q ^ j) (ph ^ j) := by
  obtain ⟨⟨d, hd, hQ⟩, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨d * j, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    by rw [hQ, pow_mul]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction j generalizing x with
    | zero => exact ⟨x, rfl⟩
    | succ j ih =>
      obtain ⟨y, hy⟩ := h2 x
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · exact ⟨y, by simpa using hy⟩
      obtain ⟨z, hz⟩ := ih hj' y
      exact ⟨z, by rw [pow_succ]; show (ph ^ j) (ph _) = _; rw [hy, hz]⟩
  · intro x
    induction j generalizing x with
    | zero => exact ⟨x, rfl⟩
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · obtain ⟨y, hy⟩ := h3 x
        exact ⟨y, by simpa using hy⟩
      obtain ⟨y, hy⟩ := ih hj' x
      obtain ⟨z, hz⟩ := h3 y
      exact ⟨z, by rw [pow_succ]; show ph.symm ((ph ^ j).symm _) = _; rw [hy, hz]⟩
  · intro c
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      show (ph ^ j) (ph _) = _
      rw [h4 c, map_pow, ih, ← pow_mul, ← pow_succ]
  · intro x
    refine (h5 x).subset ?_
    rintro y ⟨m, rfl⟩
    exact ⟨j * m, by rw [powCoe, ← Function.iterate_mul]⟩
  · intro W
    clear hj
    induction j generalizing W with
    | zero => exact Iff.rfl
    | succ j ih =>
      rw [ih W, h6 (W.comap (ph ^ j).toRingHom), ValuationSubring.comap_comap]
      rfl

theorem frobeniusPowersCompatible_holds : FrobeniusPowersCompatible := by
  intro k L A _ _ _ _ _ l S O _ n Q ph ρ Φ hF hc j hj
  refine ⟨powFrob hF j hj, ?_, ?_⟩
  · clear hj
    induction j with
    | zero =>
      intro g g' hg v
      have : g' = g := AlgEquiv.ext fun x => (hg x).trans rfl
      subst this
      rfl
    | succ j ih =>
      intro g g' hg v
      obtain ⟨h, hh⟩ := powConj_exists hF g
      rw [pow_succ]
      show (Φ ^ j) (Φ (ρ g v)) = ρ g' ((Φ ^ j) (Φ v))
      rw [hc g h hh, ih h g' (powConj_step j hh hg)]
  · intro T hT
    clear hj
    induction j with
    | zero =>
      intro z g g' hg
      have : g' = g := AlgEquiv.ext fun x => (hg x).trans rfl
      subst this
      ext v
      rfl
    | succ j ih =>
      intro z g g' hg
      obtain ⟨h, hh⟩ := powConj_exists hF g
      rw [pow_succ]
      show ((T ^ j) (T z)).1 g' = _
      rw [ih (T z) h g' (powConj_step j hh hg), hT z g h hh]
      ext v
      rfl

theorem lFunctionRational_of_semidirect_of_eigenvalues (hBr : GeometricTowerSemidirectMap) (hLA : CocycleOperatorEigenvalues) : EigenvalueRatioUnit.LFunctionRationalOfTraceFormula := lFunctionRationalOfTraceFormula_of_powers hBr hLA frobeniusPowersCompatible_holds

end FrobeniusPowerCocycle
end G
end PadicSections
