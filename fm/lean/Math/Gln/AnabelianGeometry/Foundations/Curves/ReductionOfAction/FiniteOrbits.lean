import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ResidueCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugationCompatibility
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ActionOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace InertiaOrbitAction

open B

variable {p l n : ℕ} {K L A L' A' : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L]
  [Algebra L A] [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
  {S : Fin n → HPlace (HE.Cl K) L} {S' : Fin n → HPlace (HR.kF (K := K) p) L'}
  {W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S))}
  (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
  (hr : Function.Surjective r) (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : twT (HE.Cl K) L A l (Set.range S)) < 1)
  (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))
  (hW : W.comap gh.toRingHom = W) (σL : L ≃+* L)

theorem overRange_iff {k L' T : Type} [Field k] [Field L'] [Algebra k L'] [Field T] [Algebra L' T]
    (S' : Fin n → HPlace k L') (X : ValuationSubring T) :
    twOverSet k L' (Set.range S') T X ↔ ∃ i, twOverSet k L' {S' i} T X := by
  constructor
  · rintro ⟨V, ⟨i, rfl⟩, h⟩; exact ⟨i, S' i, rfl, h⟩
  · rintro ⟨i, V, hV, h⟩
    rw [Set.mem_singleton_iff] at hV; subst hV
    exact ⟨S' i, ⟨i, rfl⟩, h⟩

variable (hgh : ∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (σL y))
  (hon : ∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : L', r ⟨_, h⟩ = algebraMap L' _ y)
  (honto : ∀ y : L', ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap L' _ y)

include hgh honto in
theorem inert (hv : ∀ x : L, algebraMap L _ x ∈ W →
      W.valuation (algebraMap L (twT (HE.Cl K) L A l (Set.range S)) (σL x - x)) < 1) (y : L') :
    ReducedAutomorphismAction.phb r hr hk gh hW (algebraMap L' _ y) = algebraMap L' _ y := by
  obtain ⟨x, h, hx⟩ := honto y
  obtain ⟨h', e⟩ := ReducedActionConjugation.ph_alg r hr hk gh hW σL hgh x h
  rw [← hx, e]
  have : r ⟨_, h'⟩ - r ⟨_, h⟩ = 0 := by
    rw [← map_sub]
    apply (hk _).mpr
    show W.valuation (algebraMap L _ (σL x) - algebraMap L _ x) < 1
    rw [← map_sub]; exact hv x h
  exact sub_eq_zero.mp this

include hgh honto in
theorem orbit (hfin : ∀ x : L, {y | ∃ m : ℕ, (⇑σL)^[m] x = y}.Finite) (y : L') :
    {z | ∃ m : ℕ, (⇑(ReducedAutomorphismAction.phb r hr hk gh hW))^[m] (algebraMap L' _ y) = z}.Finite := by
  obtain ⟨x0, h0, hx0⟩ := honto y
  have claim : ∀ m : ℕ, ∃ h : algebraMap L _ ((⇑σL)^[m] x0) ∈ W,
      (⇑(ReducedAutomorphismAction.phb r hr hk gh hW))^[m] (algebraMap L' _ y) = r ⟨_, h⟩ := by
    intro m
    induction m with
    | zero => exact ⟨h0, hx0.symm⟩
    | succ m ih =>
      obtain ⟨h, e⟩ := ih
      obtain ⟨h', e'⟩ := ReducedActionConjugation.ph_alg r hr hk gh hW σL hgh _ h
      refine ⟨by rw [Function.iterate_succ_apply']; exact h', ?_⟩
      rw [Function.iterate_succ_apply', e, e']
      exact congrArg r (Subtype.ext (congrArg (algebraMap L _) (Function.iterate_succ_apply' _ m x0).symm))
  classical
  let f : L → twT (HR.kF (K := K) p) L' A' l (Set.range S') :=
    fun x => if h : algebraMap L _ x ∈ W then r ⟨_, h⟩ else 0
  refine ((hfin x0).image f).subset ?_
  rintro z ⟨m, hm⟩
  obtain ⟨h, e⟩ := claim m
  refine ⟨(⇑σL)^[m] x0, ⟨m, rfl⟩, ?_⟩
  simp only [f, dif_pos h]
  rw [← hm, e]

end InertiaOrbitAction
end G
end PadicSections
