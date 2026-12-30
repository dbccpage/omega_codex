import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.DegreeInvariance

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section D

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem isExp_push_aut_iff (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (t f : C.F) (a : ℤ → Ω) :
    C.IsExp (B.HPlace.push (ka γ) V) (γ t) (γ f) a ↔ C.IsExp V t f a := by
  have key : ∀ (M : ℤ) (N : ℕ),
      (B.HPlace.push (ka γ) V).1.valuation
          (γ f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (a i) * (γ t) ^ (-i)) ≤
        (B.HPlace.push (ka γ) V).1.valuation (γ t) ^ ((N : ℤ) + 1) ↔
      V.1.valuation (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (a i) * t ^ (-i)) ≤
        V.1.valuation t ^ ((N : ℤ) + 1) := by
    intro M N
    have e : γ f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (a i) * (γ t) ^ (-i) =
        γ (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (a i) * t ^ (-i)) := by
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, AlgEquiv.commutes, map_zpow₀]
    rw [e]
    simpa only [map_zpow₀] using
      valuation_push_le_iff γ V (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (a i) * t ^ (-i))
        (t ^ ((N : ℤ) + 1))
  unfold Cv.IsExp
  constructor
  · rintro ⟨M, hM, hN⟩
    exact ⟨M, hM, fun N => (key M N).1 (hN N)⟩
  · rintro ⟨M, hM, hN⟩
    exact ⟨M, hM, fun N => (key M N).2 (hN N)⟩

theorem cf_push_apply (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (t : C.F) (j : ℤ) (f : C.F) :
    C.cf (B.HPlace.push (ka γ) V) (γ t) j (γ f) = C.cf V t j f := by
  have e : (fun a => C.IsExp (B.HPlace.push (ka γ) V) (γ t) (γ f) a) = (fun a => C.IsExp V t f a) :=
    funext fun a => propext (isExp_push_aut_iff γ V t f a)
  have g : ∀ P Q : (ℤ → Ω) → Prop, P = Q →
      (if h : ∃ a, P a then Classical.choose h j else 0) =
        (if h : ∃ a, Q a then Classical.choose h j else 0) := by
    intro P Q hPQ; subst hPQ; rfl
  exact g _ _ e

end D

end PadicSections.G.Mv
